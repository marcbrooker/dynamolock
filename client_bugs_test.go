/*
Copyright 2026 U. Cirello (cirello.io and github.com/cirello-io)

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
*/

package dynamolock_test

import (
	"context"
	"errors"
	"sync"
	"testing"
	"time"

	dynamolock "cirello.io/dynamolock/v5"
	"github.com/aws/aws-sdk-go-v2/aws"
	"github.com/aws/aws-sdk-go-v2/service/dynamodb"
	"github.com/aws/aws-sdk-go-v2/service/dynamodb/types"
)

func TestIssue56(t *testing.T) {
	t.Parallel()
	svc := dynamodb.NewFromConfig(defaultConfig(t))
	lockClient, err := dynamolock.New(svc,
		"locksIssue56",
		dynamolock.WithLeaseDuration(3*time.Second),
		dynamolock.WithHeartbeatPeriod(100*time.Millisecond),
		dynamolock.WithOwnerName("TestIssue56"),
		dynamolock.WithPartitionKeyName("key"),
	)
	if err != nil {
		t.Fatal(err)
	}
	_, _ = lockClient.CreateTable(context.Background(), "locksIssue56",
		dynamolock.WithProvisionedThroughput(&types.ProvisionedThroughput{
			ReadCapacityUnits:  aws.Int64(1000),
			WriteCapacityUnits: aws.Int64(1000),
		}),
		dynamolock.WithCustomPartitionKeyName("key"),
	)

	var (
		wg    sync.WaitGroup
		count = 0
	)

	const (
		expectedTimeoutMinimumAge = 15 * time.Second
		expectedCount             = 100
	)

	for range expectedCount {
		wg.Go(func() {
			for {
				lock, errAcquire := lockClient.AcquireLock(
					context.Background(),
					"key",
					dynamolock.WithAdditionalTimeToWaitForLock(expectedTimeoutMinimumAge),
					dynamolock.WithRefreshPeriod(100*time.Millisecond),
				)
				switch errAcquire {
				case nil:
					count++
					_, _ = lockClient.ReleaseLock(context.Background(), lock)
					return
				default:
					var errTimeout *dynamolock.TimeoutError
					if !errors.As(errAcquire, &errTimeout) {
						t.Error("unexpected error:", errAcquire)
						return
					}
					if errTimeout.Age < expectedTimeoutMinimumAge {
						t.Error("timeout happened too fast:", errTimeout.Age)
						return
					}
				}
			}
		})
	}

	wg.Wait()
	if count != expectedCount {
		t.Fatal("did not achieve expected count:", count)
	}
}

// A lock item without a leaseDuration attribute is not a valid lease. It must
// not be treated as a zero-length lease that any client can take at once.
func TestMissingLeaseDurationIsNotTakenAtOnce(t *testing.T) {
	t.Parallel()
	const table = "locksMissingLeaseDuration"
	svc := dynamodb.NewFromConfig(defaultConfig(t))
	c, err := dynamolock.New(svc, table,
		dynamolock.WithLeaseDuration(3*time.Second),
		dynamolock.WithHeartbeatPeriod(100*time.Millisecond),
		dynamolock.WithOwnerName("TestMissingLeaseDuration"),
	)
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = c.Close(context.Background()) }()
	_, _ = c.CreateTable(context.Background(), table,
		dynamolock.WithProvisionedThroughput(&types.ProvisionedThroughput{
			ReadCapacityUnits:  aws.Int64(100),
			WriteCapacityUnits: aws.Int64(100),
		}),
	)
	_, err = svc.PutItem(context.Background(), &dynamodb.PutItemInput{
		TableName: aws.String(table),
		Item: map[string]types.AttributeValue{
			"key":                 &types.AttributeValueMemberS{Value: "k"},
			"ownerName":           &types.AttributeValueMemberS{Value: "someone else"},
			"recordVersionNumber": &types.AttributeValueMemberS{Value: "1"},
		},
	})
	if err != nil {
		t.Fatal(err)
	}
	ctx, cancel := context.WithTimeout(context.Background(), 2*time.Second)
	defer cancel()
	l, err := c.AcquireLock(ctx, "k", dynamolock.WithRefreshPeriod(50*time.Millisecond))
	if err == nil {
		_ = l.Close(context.Background())
		t.Fatal("took a lock item that has no leaseDuration")
	}
}
