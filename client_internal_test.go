/*
Copyright 2026 U. Cirello (cirello.io and github.com/cirello-io) & cirello.io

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

package dynamolock

import (
	"context"
	"strconv"
	"sync"
	"testing"
	"time"

	"cirello.io/dynamolock/v5/internal/core"
	"github.com/aws/aws-sdk-go-v2/service/dynamodb"
	"github.com/aws/aws-sdk-go-v2/service/dynamodb/types"
)

//go:generate go run cirello.io/moq -out client_mock_dynamo_db_client_test.go . DynamoDBClient:mockDynamoDBClient

/*
This test checks for lock leaks during closing, that is, to make sure that no locks
are able to be acquired while the client is closing, and to ensure that we don't have
any locks in the internal lock map after a client is closed.
*/
func TestCloseRace(t *testing.T) {
	mockSvc := &mockDynamoDBClient{
		GetItemFunc: func(ctx context.Context, params *dynamodb.GetItemInput, optFns ...func(*dynamodb.Options)) (*dynamodb.GetItemOutput, error) {
			return &dynamodb.GetItemOutput{}, nil
		},
		PutItemFunc: func(ctx context.Context, params *dynamodb.PutItemInput, optFns ...func(*dynamodb.Options)) (*dynamodb.PutItemOutput, error) {
			return &dynamodb.PutItemOutput{}, nil
		},
		UpdateItemFunc: func(ctx context.Context, params *dynamodb.UpdateItemInput, optFns ...func(*dynamodb.Options)) (*dynamodb.UpdateItemOutput, error) {
			return &dynamodb.UpdateItemOutput{}, nil
		},
	}
	// Most of the input into New isn't relevant since we're mocking
	lockClient, err := New(mockSvc, "locksCloseRace",
		WithLeaseDuration(3*time.Second),
		WithHeartbeatPeriod(100*time.Millisecond),
		WithOwnerName("CloseRace"),
		WithPartitionKeyName("key"),
	)
	if err != nil {
		t.Fatal(err)
	}

	var wg sync.WaitGroup
	n := 500

	// Create goroutines that acquire a lock
	for i := range n {
		si := i
		wg.Go(func() {
			_, _ = lockClient.AcquireLock(context.Background(), strconv.Itoa(si))
		})
	}

	// Close the lock client
	wg.Go(func() {
		_ = lockClient.Close(context.Background())
	})

	// Check for any leaked locks
	wg.Wait()
	length := 0
	lockClient.locks.Range(func(_ *Lock, _ struct{}) bool {
		length++
		return true
	})

	if length > 0 {
		t.Fatalf("lock client still has %d locks after Close()", length)
	}
}

// TestDecodeFailsClosed checks spec P10: an item with a protocol attribute
// missing, mistyped or out of range does not decode.
func TestDecodeFailsClosed(t *testing.T) {
	c := &Client{partitionKeyName: "key"}
	good := func() map[string]types.AttributeValue {
		return c.encode("k", item{rec: core.Record{Owner: 7, Fence: 2, Version: 3, Writer: 9}, leaseMs: 20000,
			ownerName: "o", data: []byte("d")})
	}
	it, err := c.decode(good())
	if err != nil {
		t.Fatal(err)
	}
	if it.rec != (core.Record{Owner: 7, Fence: 2, Version: 3, Writer: 9}) || it.leaseMs != 20000 ||
		it.ownerName != "o" || string(it.data) != "d" || len(it.extra) != 0 {
		t.Fatalf("round trip: %+v", it)
	}
	for name, mutate := range map[string]func(map[string]types.AttributeValue){
		"missing lease":   func(m map[string]types.AttributeValue) { delete(m, attrLeaseMs) },
		"string lease":    func(m map[string]types.AttributeValue) { m[attrLeaseMs] = &types.AttributeValueMemberS{Value: "20s"} },
		"zero lease":      func(m map[string]types.AttributeValue) { m[attrLeaseMs] = numAttr(0) },
		"missing version": func(m map[string]types.AttributeValue) { delete(m, attrVersion) },
		"negative fence":  func(m map[string]types.AttributeValue) { m[attrFence] = &types.AttributeValueMemberN{Value: "-1"} },
		"huge writer": func(m map[string]types.AttributeValue) {
			m[attrWriter] = &types.AttributeValueMemberN{Value: "9223372036854775808"}
		},
		"fence > version":   func(m map[string]types.AttributeValue) { m[attrFence] = numAttr(4) },
		"missing released":  func(m map[string]types.AttributeValue) { delete(m, attrReleased) },
		"string released":   func(m map[string]types.AttributeValue) { m[attrReleased] = &types.AttributeValueMemberS{Value: "1"} },
		"zero owner":        func(m map[string]types.AttributeValue) { m[attrOwnerID] = numAttr(0) },
		"upstream format":   func(m map[string]types.AttributeValue) { delete(m, attrVersion); delete(m, attrFence) },
		"numeric data":      func(m map[string]types.AttributeValue) { m[attrData] = numAttr(1) },
		"numeric ownerName": func(m map[string]types.AttributeValue) { m[attrOwnerName] = numAttr(1) },
	} {
		m := good()
		mutate(m)
		if _, err := c.decode(m); err == nil {
			t.Errorf("%s: decoded", name)
		}
	}
}
