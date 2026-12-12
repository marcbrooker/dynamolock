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

// TestHeartbeatLostAnswerKeepsLock checks that a heartbeat that landed but
// whose answer was lost (see issue #280) does not make the client lose a lock
// that the item still names it as holding. The failed heartbeat reports its
// error; the next one must succeed.
func TestHeartbeatLostAnswerKeepsLock(t *testing.T) {
	t.Parallel()
	const table = "heartbeatLostAnswerKeepsLock"
	svc := &interceptedDynamoDBClient{
		DynamoDBClient: dynamodb.NewFromConfig(defaultConfig(t)),
	}
	c, err := dynamolock.New(svc, table,
		dynamolock.WithLeaseDuration(3*time.Second),
		dynamolock.WithOwnerName("TestHeartbeatLostAnswerKeepsLock"),
		dynamolock.DisableHeartbeat(),
		dynamolock.WithPartitionKeyName("key"),
	)
	if err != nil {
		t.Fatal(err)
	}
	_, _ = c.CreateTable(context.Background(), table,
		dynamolock.WithProvisionedThroughput(&types.ProvisionedThroughput{
			ReadCapacityUnits:  aws.Int64(5),
			WriteCapacityUnits: aws.Int64(5),
		}),
		dynamolock.WithCustomPartitionKeyName("key"),
	)
	lock, err := c.AcquireLock(context.Background(), "k")
	if err != nil {
		t.Fatal(err)
	}
	var failOnce sync.Once
	svc.updateItemPost = func(out *dynamodb.UpdateItemOutput, err error) (*dynamodb.UpdateItemOutput, error) {
		failOnce.Do(func() {
			out, err = nil, errors.New("read tcp: connection reset by peer")
		})
		return out, err
	}
	if err := c.SendHeartbeat(context.Background(), lock); err == nil {
		t.Fatal("the lost answer was not reported")
	}
	if err := c.SendHeartbeat(context.Background(), lock); err != nil {
		t.Fatal("lock lost after a heartbeat whose answer was lost:", err)
	}
}
