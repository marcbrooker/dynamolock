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

package dynamolock

import (
	"context"
	"errors"
	"fmt"

	"github.com/aws/aws-sdk-go-v2/aws"
	"github.com/aws/aws-sdk-go-v2/service/dynamodb"
	"github.com/aws/aws-sdk-go-v2/service/dynamodb/types"
)

// TransactionalDynamoDBClient is a DynamoDBClient that also runs
// transactions. Client.FencedWrite needs one; *dynamodb.Client is one.
type TransactionalDynamoDBClient interface {
	DynamoDBClient
	TransactWriteItems(
		ctx context.Context,
		params *dynamodb.TransactWriteItemsInput,
		optFns ...func(*dynamodb.Options),
	) (*dynamodb.TransactWriteItemsOutput, error)
}

// FencedOutcome is the result of a fenced write.
type FencedOutcome int

const (
	// FencedApplied: the lock item still named the session, and the writes
	// were applied.
	FencedApplied FencedOutcome = iota + 1
	// FencedRejected: the lock item no longer names the session (another
	// client has taken it, or it was released); nothing was applied. Stop:
	// the lock is lost.
	FencedRejected
	// FencedRetry: nothing was applied, for a reason other than the lock
	// check (a condition of the caller's own, a conflicting transaction,
	// throttling). Retry if that makes sense.
	FencedRetry
	// FencedUnknown: the writes may or may not have been applied, now or
	// later. Retry only writes with a condition of their own that fails if
	// the first attempt landed.
	FencedUnknown
	// FencedFatal: a configuration or permission error; nothing was applied.
	FencedFatal
)

func (o FencedOutcome) String() string {
	switch o {
	case FencedApplied:
		return "applied"
	case FencedRejected:
		return "rejected"
	case FencedRetry:
		return "retry"
	case FencedUnknown:
		return "unknown"
	case FencedFatal:
		return "fatal"
	}
	return fmt.Sprintf("FencedOutcome(%d)", int(o))
}

// ErrNotTransactional reports a FencedWrite on a client whose DynamoDBClient
// does not implement TransactionalDynamoDBClient.
var ErrNotTransactional = errors.New("dynamolock: the DynamoDB client does not implement TransactWriteItems")

// ErrFencedLockTable reports a fenced write that would write the lock table.
var ErrFencedLockTable = errors.New("dynamolock: fenced writes may not write the lock table")

// FencedWrite applies items in one DynamoDB transaction together with a check
// that the lock item still names this session: same owner, same fence, not
// released (docs/spec.md 3.5, P3). If another client has taken the lock since,
// nothing is applied. This holds whatever the clocks and pauses do: the check
// is made by DynamoDB, not by this client's clock, so it works even after
// IsExpired has become true. The items may not write the lock table.
//
// The error is non-nil exactly for FencedRetry, FencedUnknown and FencedFatal
// (and for a Lock that is not held, or items that write the lock table,
// with nothing sent).
func (c *Client) FencedWrite(ctx context.Context, lockItem *Lock, items []types.TransactWriteItem) (FencedOutcome, error) {
	tx, ok := c.dynamoDB.(TransactionalDynamoDBClient)
	if !ok {
		return FencedFatal, ErrNotTransactional
	}
	if lockItem == nil || lockItem.client != c || lockItem.readOnly {
		return FencedFatal, ErrOwnerMismatched
	}
	fence := lockItem.Fence()
	if fence == 0 {
		return FencedRejected, nil
	}
	for _, it := range items {
		if writesTable(it, c.tableName) {
			return FencedFatal, ErrFencedLockTable
		}
	}
	check := types.TransactWriteItem{ConditionCheck: &types.ConditionCheck{
		TableName:           aws.String(c.tableName),
		Key:                 c.itemKey(lockItem.key),
		ConditionExpression: aws.String("#o = :o AND #f = :f AND #r = :false"),
		ExpressionAttributeNames: map[string]string{
			"#o": attrOwnerID, "#f": attrFence, "#r": attrReleased,
		},
		ExpressionAttributeValues: map[string]types.AttributeValue{
			":o":     numAttr(c.owner),
			":f":     numAttr(fence),
			":false": &types.AttributeValueMemberBOOL{Value: false},
		},
	}}
	ctx, cancel := context.WithTimeout(ctx, c.rpcTimeout)
	defer cancel()
	_, err := tx.TransactWriteItems(ctx, &dynamodb.TransactWriteItemsInput{
		TransactItems: append([]types.TransactWriteItem{check}, items...),
	})
	if err == nil {
		return FencedApplied, nil
	}
	var tce *types.TransactionCanceledException
	if errors.As(err, &tce) {
		if len(tce.CancellationReasons) > 0 && aws.ToString(tce.CancellationReasons[0].Code) == "ConditionalCheckFailed" {
			return FencedRejected, nil
		}
		return FencedRetry, err
	}
	if isFatal(err) {
		return FencedFatal, err
	}
	return FencedUnknown, err
}

func writesTable(it types.TransactWriteItem, table string) bool {
	switch {
	case it.Put != nil:
		return aws.ToString(it.Put.TableName) == table
	case it.Update != nil:
		return aws.ToString(it.Update.TableName) == table
	case it.Delete != nil:
		return aws.ToString(it.Delete.TableName) == table
	case it.ConditionCheck != nil:
		return aws.ToString(it.ConditionCheck.TableName) == table
	}
	return false
}
