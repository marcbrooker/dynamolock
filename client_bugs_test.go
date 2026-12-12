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

// Without a margin, the holder's IsExpired turns true one lease after its
// write and a waiter takes over one lease after its own read, a few
// milliseconds apart. A holder that checked IsExpired and then paused (or whose
// clock runs fast) acts while the waiter already holds the lock. WithLeaseMargin
// makes the holder give up earlier than any waiter can take over.
func TestLeaseMarginSeparatesHolderFromTakeover(t *testing.T) {
	t.Parallel()
	const (
		table  = "locksLeaseMargin"
		margin = 300 * time.Millisecond
		pause  = margin / 2 // delay between the check and the action it guards
	)
	svc := dynamodb.NewFromConfig(defaultConfig(t))
	newClient := func(name string, opts ...dynamolock.ClientOption) *dynamolock.Client {
		t.Helper()
		opts = append([]dynamolock.ClientOption{
			dynamolock.WithLeaseDuration(time.Second),
			dynamolock.DisableHeartbeat(),
			dynamolock.WithOwnerName(name),
		}, opts...)
		c, err := dynamolock.New(svc, table, opts...)
		if err != nil {
			t.Fatal(err)
		}
		t.Cleanup(func() { _ = c.Close(context.Background()) })
		return c
	}
	holder := newClient("holder", dynamolock.WithLeaseMargin(margin))
	waiter := newClient("waiter")
	_, _ = holder.CreateTable(context.Background(), table,
		dynamolock.WithProvisionedThroughput(&types.ProvisionedThroughput{
			ReadCapacityUnits:  aws.Int64(100),
			WriteCapacityUnits: aws.Int64(100),
		}),
	)

	l, err := holder.AcquireLock(context.Background(), "k")
	if err != nil {
		t.Fatal(err)
	}
	type result struct {
		at  time.Time
		err error
	}
	done := make(chan result, 1)
	go func() {
		_, err := waiter.AcquireLock(context.Background(), "k",
			dynamolock.WithRefreshPeriod(10*time.Millisecond))
		done <- result{time.Now(), err}
	}()
	var lastValid time.Time
	for !l.IsExpired() {
		lastValid = time.Now()
		time.Sleep(time.Millisecond)
	}
	r := <-done
	if r.err != nil {
		t.Fatal(r.err)
	}
	if lastValid.IsZero() {
		t.Fatal("the holder's lock was expired from the start")
	}
	if !lastValid.Add(pause).Before(r.at) {
		t.Fatalf("the holder's last valid check was only %v before the takeover; an action %v later overlaps it",
			r.at.Sub(lastValid), pause)
	}
}

func TestLeaseMarginValidation(t *testing.T) {
	t.Parallel()
	svc := dynamodb.NewFromConfig(defaultConfig(t))
	for name, margin := range map[string]time.Duration{
		"negative":             -time.Second,
		"leaves too little":    9 * time.Second,
		"as long as the lease": 10 * time.Second,
	} {
		_, err := dynamolock.New(svc, "locks",
			dynamolock.WithLeaseDuration(10*time.Second),
			dynamolock.WithHeartbeatPeriod(time.Second),
			dynamolock.WithLeaseMargin(margin),
		)
		if err == nil {
			t.Errorf("%s: accepted margin %v", name, margin)
		}
	}
}
