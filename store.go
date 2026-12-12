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
	"maps"
	"strconv"

	"cirello.io/dynamolock/v5/internal/core"
	"github.com/aws/aws-sdk-go-v2/aws"
	"github.com/aws/aws-sdk-go-v2/service/dynamodb"
	"github.com/aws/aws-sdk-go-v2/service/dynamodb/types"
	"github.com/aws/smithy-go"
)

// The lock item's attributes (spec 1.2).
const (
	attrOwnerID   = "ownerId"
	attrOwnerName = "ownerName"
	attrFence     = "fence"
	attrVersion   = "version"
	attrLeaseMs   = "leaseMs"
	attrReleased  = "released"
	attrWriter    = "writer"
	attrData      = "data"
)

// protocolAttrs are the attributes the codec owns; additional attributes
// may not use them.
var protocolAttrs = []string{attrOwnerID, attrOwnerName, attrFence, attrVersion, attrLeaseMs,
	attrReleased, attrWriter, attrData}

const maxInt63 = 1<<63 - 1

// item is a decoded lock item: the protocol record plus what rides along.
type item struct {
	rec       core.Record
	leaseMs   uint64
	ownerName string
	data      []byte
	extra     map[string]types.AttributeValue
}

func numAttr(v uint64) *types.AttributeValueMemberN {
	return &types.AttributeValueMemberN{Value: strconv.FormatUint(v, 10)}
}

// encode builds the DynamoDB item for it under key (spec 1.2).
func (c *Client) encode(key string, it item) map[string]types.AttributeValue {
	m := make(map[string]types.AttributeValue, len(it.extra)+10)
	maps.Copy(m, it.extra)
	maps.Copy(m, c.itemKey(key))
	m[attrOwnerID] = numAttr(it.rec.Owner)
	m[attrOwnerName] = &types.AttributeValueMemberS{Value: it.ownerName}
	m[attrFence] = numAttr(it.rec.Fence)
	m[attrVersion] = numAttr(it.rec.Version)
	m[attrLeaseMs] = numAttr(it.leaseMs)
	m[attrReleased] = &types.AttributeValueMemberBOOL{Value: it.rec.Released}
	m[attrWriter] = numAttr(it.rec.Writer)
	if it.data != nil {
		m[attrData] = &types.AttributeValueMemberB{Value: it.data}
	}
	return m
}

// DecodeError reports a lock item that does not decode: a protocol attribute
// is missing, of the wrong type or out of range (spec P10). The client never
// takes a lock whose item it cannot decode.
type DecodeError struct {
	Attribute string
	Reason    string
}

func (e *DecodeError) Error() string {
	return fmt.Sprintf("dynamolock: lock item attribute %q %s", e.Attribute, e.Reason)
}

func decodeNum(m map[string]types.AttributeValue, name string, lo uint64) (uint64, error) {
	v, ok := m[name]
	if !ok {
		return 0, &DecodeError{name, "is missing"}
	}
	n, ok := v.(*types.AttributeValueMemberN)
	if !ok {
		return 0, &DecodeError{name, "is not a number"}
	}
	x, err := strconv.ParseUint(n.Value, 10, 64)
	if err != nil || x < lo || x > maxInt63 {
		return 0, &DecodeError{name, fmt.Sprintf("is out of range: %q", n.Value)}
	}
	return x, nil
}

// decode parses a lock item strictly (spec P10).
func (c *Client) decode(m map[string]types.AttributeValue) (item, error) {
	var it item
	var err error
	if it.rec.Owner, err = decodeNum(m, attrOwnerID, 1); err != nil {
		return item{}, err
	}
	if it.rec.Fence, err = decodeNum(m, attrFence, 1); err != nil {
		return item{}, err
	}
	if it.rec.Version, err = decodeNum(m, attrVersion, 1); err != nil {
		return item{}, err
	}
	if it.rec.Writer, err = decodeNum(m, attrWriter, 0); err != nil {
		return item{}, err
	}
	// The checks the refinement relies on (version >= 1, fence <= version)
	// are the proved core.RecordValid; the checks above only locate the
	// attribute for the error message.
	if !core.RecordValid(it.rec) {
		return item{}, &DecodeError{attrFence, "exceeds version"}
	}
	if it.leaseMs, err = decodeNum(m, attrLeaseMs, 1); err != nil {
		return item{}, err
	}
	rel, ok := m[attrReleased].(*types.AttributeValueMemberBOOL)
	if !ok {
		return item{}, &DecodeError{attrReleased, "is missing or not a boolean"}
	}
	it.rec.Released = rel.Value
	if s, ok := m[attrOwnerName].(*types.AttributeValueMemberS); ok {
		it.ownerName = s.Value
	} else if _, present := m[attrOwnerName]; present {
		return item{}, &DecodeError{attrOwnerName, "is not a string"}
	}
	if d, present := m[attrData]; present {
		b, ok := d.(*types.AttributeValueMemberB)
		if !ok {
			return item{}, &DecodeError{attrData, "is not binary"}
		}
		it.data = b.Value
	}
	it.extra = make(map[string]types.AttributeValue)
	for k, v := range m {
		if !c.isReservedAttr(k) {
			it.extra[k] = v
		}
	}
	return it, nil
}

func (c *Client) isReservedAttr(k string) bool {
	if k == c.partitionKeyName || (c.sortKeyName != "" && k == c.sortKeyName) {
		return true
	}
	for _, a := range protocolAttrs {
		if k == a {
			return true
		}
	}
	return false
}

func (c *Client) itemKey(key string) map[string]types.AttributeValue {
	m := map[string]types.AttributeValue{
		c.partitionKeyName: &types.AttributeValueMemberS{Value: key},
	}
	if c.sortKeyName != "" {
		m[c.sortKeyName] = &types.AttributeValueMemberS{Value: c.sortKeyValue}
	}
	return m
}

// errorClass sorts a store error (spec 1.3): a request that certainly cannot
// succeed is fatal; anything else may have been applied.
func isFatal(err error) bool {
	var apiErr smithy.APIError
	if errors.As(err, &apiErr) {
		switch apiErr.ErrorCode() {
		case "ResourceNotFoundException", "AccessDeniedException", "ValidationException",
			"UnrecognizedClientException", "MissingAuthenticationToken", "InvalidSignatureException",
			"IncompleteSignature", "SerializationException":
			return true
		}
	}
	// The SDK failed to serialize the request: it was never sent.
	var serr *smithy.SerializationError
	return errors.As(err, &serr)
}

// readResult is a read's outcome: the item (absent unless present), or a
// failure, transient unless fatal.
type readResult struct {
	ev      core.Event // what the core is told (core.ReadEvent), unless err is set
	present bool
	it      item
	err     error
	fatal   bool
}

func (c *Client) read(ctx context.Context, key string) readResult {
	ctx, cancel := context.WithTimeout(ctx, c.rpcTimeout)
	defer cancel()
	out, err := c.dynamoDB.GetItem(ctx, &dynamodb.GetItemInput{
		ConsistentRead: aws.Bool(true),
		TableName:      aws.String(c.tableName),
		Key:            c.itemKey(key),
	})
	if err != nil {
		if !isFatal(err) {
			c.budget.failed()
		}
		return readResult{ev: core.ReadEvent(core.ReadError, core.Record{}), err: err, fatal: isFatal(err)}
	}
	c.budget.answered()
	if out.Item == nil {
		return readResult{ev: core.ReadEvent(core.ReadAbsent, core.Record{})}
	}
	it, err := c.decode(out.Item)
	if err != nil {
		return readResult{err: err, fatal: true}
	}
	return readResult{ev: core.ReadEvent(core.ReadFound, it.rec), present: true, it: it}
}

// casResult is a conditional write's outcome (spec 1.3).
type casResult struct {
	ev    core.Event // what the core is told (core.CasEvent), unless fatal
	it    item       // for a conflict with a record: the record as it was
	err   error      // fatal error, or the cause of an Unknown
	fatal bool
}

// cas writes it under key if the record's version is expect (absent unless
// hasExpect).
func (c *Client) cas(ctx context.Context, key string, hasExpect bool, expect uint64, it item) casResult {
	in := &dynamodb.PutItemInput{
		TableName:                           aws.String(c.tableName),
		Item:                                c.encode(key, it),
		ReturnValuesOnConditionCheckFailure: types.ReturnValuesOnConditionCheckFailureAllOld,
	}
	if hasExpect {
		in.ConditionExpression = aws.String("#v = :v")
		in.ExpressionAttributeNames = map[string]string{"#v": attrVersion}
		in.ExpressionAttributeValues = map[string]types.AttributeValue{":v": numAttr(expect)}
	} else {
		in.ConditionExpression = aws.String("attribute_not_exists(#k)")
		in.ExpressionAttributeNames = map[string]string{"#k": c.partitionKeyName}
	}
	ctx, cancel := context.WithTimeout(ctx, c.rpcTimeout)
	defer cancel()
	_, err := c.dynamoDB.PutItem(ctx, in)
	if err == nil {
		c.budget.answered()
		return casResult{ev: core.CasEvent(core.PutApplied, hasExpect, expect, core.Record{})}
	}
	var ccf *types.ConditionalCheckFailedException
	if errors.As(err, &ccf) {
		c.budget.answered()
		if ccf.Item == nil {
			ev := core.CasEvent(core.PutCheckFailedNoItem, hasExpect, expect, core.Record{})
			return casResult{ev: ev, err: err}
		}
		cur, derr := c.decode(ccf.Item)
		if derr != nil {
			return casResult{err: derr, fatal: true}
		}
		return casResult{ev: core.CasEvent(core.PutCheckFailedItem, hasExpect, expect, cur.rec), it: cur, err: err}
	}
	if isFatal(err) {
		return casResult{err: err, fatal: true}
	}
	c.budget.failed()
	return casResult{ev: core.CasEvent(core.PutOtherError, hasExpect, expect, core.Record{}), err: err}
}
