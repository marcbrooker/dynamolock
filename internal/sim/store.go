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

// Package sim is a simulated DynamoDB for the lock client's self-checking
// workload (sim_test.go, docs/spec.md section 6).
//
// The Store is linearizable: each request is applied atomically at one
// instant. The network between a client and the Store is faulty, per
// request and at random: a request may be delayed (past the client's
// timeout, so that it lands after the client gave up), lost, applied with
// its answer lost, or applied twice (an SDK retry, whose answer the client
// sees). It is meant to run under testing/synctest, whose fake clock makes
// the delays free.
//
// The Store understands exactly the requests the lock client sends: GetItem,
// PutItem with the two conditions of store.go, and TransactWriteItems with a
// ConditionCheck on the lock item followed by Puts to another table. It is
// not a general DynamoDB.
package sim

import (
	"context"
	"errors"
	"fmt"
	"maps"
	"math/rand/v2"
	"strconv"
	"sync"
	"time"

	"github.com/aws/aws-sdk-go-v2/aws"
	"github.com/aws/aws-sdk-go-v2/service/dynamodb"
	"github.com/aws/aws-sdk-go-v2/service/dynamodb/types"
	"github.com/aws/smithy-go"
)

// Faults are the per-request fault probabilities and latencies.
type Faults struct {
	MaxLatency   time.Duration // each way, uniform in [0, MaxLatency]
	LateProb     float64       // the request is delayed by up to LateBy more
	LateBy       time.Duration
	SlowAnswer   float64 // the answer is delayed by up to SlowAnswerBy more
	SlowAnswerBy time.Duration
	LoseRequest  float64 // never applied
	LoseResponse float64 // applied, answer lost
	Duplicate    float64 // applied twice; the client sees the second answer
	// ResetAfterApply: a write is applied, then the connection fails: the client gets
	// an error at once (not a timeout of its own context).
	ResetAfterApply float64
	// Throttling: the request is refused at once, unapplied, with a
	// ThrottlingException (a failing, overloaded store).
	ThrottleReads, ThrottleWrites float64
}

// Acquisition is an applied write that started a session: fence = version.
type Acquisition struct {
	Owner, Fence uint64
	OwnerName    string // upstream's format, which has no owner id
	At           time.Time
}

// FencedWrite is an applied fenced write.
type FencedWrite struct {
	Owner, Fence uint64
	At           time.Time
}

// EventKind says what a traced store event is.
type EventKind int

const (
	// EvRead: a GetItem executed at the store.
	EvRead EventKind = iota
	// EvWrite: a PutItem executed at the store (applied or failed its
	// condition).
	EvWrite
	// EvFenced: a TransactWriteItems executed (applied or cancelled).
	EvFenced
	// EvReply: the answer to a GetItem reached the caller; Attempt names
	// the execution it came from.
	EvReply
)

// Event is one thing the store did, reported to Store.Trace for a monitor
// (monitor_test.go). Events are reported in the order the store executes
// them: Trace runs under the store's lock, except for EvReply.
type Event struct {
	Kind EventKind
	// Tag is the Conn's Tag: who sent the request.
	Tag any
	// Req numbers requests; Attempt is 1, or 2 for the second execution of
	// a duplicated request.
	Req     uint64
	Attempt int
	At      time.Time
	// Before and After are the lock item around the request (nil when
	// absent). Item is the item a PutItem carried.
	Before, After, Item map[string]types.AttributeValue
	Applied             bool
	// Owner and Fence are a fenced write's ConditionCheck values.
	Owner, Fence uint64
}

// Store is the simulated table set.
type Store struct {
	// Trace, if set before the first request, receives every Event.
	Trace func(Event)

	nextReq uint64

	LockTable string
	KeyName   string

	inflight sync.WaitGroup

	mu     sync.Mutex
	rng    *rand.Rand
	faults Faults
	tables map[string]map[string]map[string]types.AttributeValue

	// Requests counts the requests sent, by operation.
	Requests map[string]int

	Acquisitions []Acquisition
	FencedWrites []FencedWrite
	Violations   []string
}

// NewStore makes an empty store.
func NewStore(seed uint64, lockTable, keyName string, f Faults) *Store {
	return &Store{
		LockTable: lockTable,
		KeyName:   keyName,
		rng:       rand.New(rand.NewPCG(seed, seed^0x9e3779b97f4a7c15)),
		faults:    f,
		tables:    make(map[string]map[string]map[string]types.AttributeValue),
		Requests:  make(map[string]int),
	}
}

func (s *Store) coin(p float64) bool { return p > 0 && s.rng.Float64() < p }

func (s *Store) latency(max time.Duration) time.Duration {
	if max <= 0 {
		return 0
	}
	return time.Duration(s.rng.Int64N(int64(max) + 1))
}

func keyOf(m map[string]types.AttributeValue, name string) string {
	if v, ok := m[name].(*types.AttributeValueMemberS); ok {
		return v.Value
	}
	return ""
}

func num(m map[string]types.AttributeValue, name string) uint64 {
	if v, ok := m[name].(*types.AttributeValueMemberN); ok {
		x, _ := strconv.ParseUint(v.Value, 10, 64)
		return x
	}
	return 0
}

func boolean(m map[string]types.AttributeValue, name string) bool {
	v, ok := m[name].(*types.AttributeValueMemberBOOL)
	return ok && v.Value
}

func (s *Store) table(name string) map[string]map[string]types.AttributeValue {
	t, ok := s.tables[name]
	if !ok {
		t = make(map[string]map[string]types.AttributeValue)
		s.tables[name] = t
	}
	return t
}

// RequestCount is how many requests of op were sent.
func (s *Store) RequestCount(op string) int {
	s.mu.Lock()
	defer s.mu.Unlock()
	return s.Requests[op]
}

// SetFaults replaces the fault configuration.
func (s *Store) SetFaults(f Faults) {
	s.mu.Lock()
	s.faults = f
	s.mu.Unlock()
}

// Item returns a copy of the lock item under key, or nil.
func (s *Store) Item(key string) map[string]types.AttributeValue {
	s.mu.Lock()
	defer s.mu.Unlock()
	if it := s.table(s.LockTable)[key]; it != nil {
		return maps.Clone(it)
	}
	return nil
}

func (s *Store) violate(format string, args ...any) {
	s.Violations = append(s.Violations, fmt.Sprintf(format, args...))
}

// reqInfo identifies one execution of a request, for tracing.
type reqInfo struct {
	conn    *Conn
	id      uint64
	attempt int
}

func (s *Store) trace(ri reqInfo, ev Event) {
	if s.Trace != nil {
		ev.Tag, ev.Req, ev.Attempt, ev.At = ri.conn.Tag, ri.id, ri.attempt, time.Now()
		s.Trace(ev)
	}
}

func (s *Store) get(in *dynamodb.GetItemInput, ri reqInfo) (*dynamodb.GetItemOutput, error) {
	s.mu.Lock()
	defer s.mu.Unlock()
	if !aws.ToBool(in.ConsistentRead) {
		s.violate("GetItem without ConsistentRead (A5)")
	}
	it := s.table(aws.ToString(in.TableName))[keyOf(in.Key, s.KeyName)]
	if s.Trace != nil && aws.ToString(in.TableName) == s.LockTable {
		s.trace(ri, Event{Kind: EvRead, After: maps.Clone(it)})
	}
	if it == nil {
		return &dynamodb.GetItemOutput{}, nil
	}
	return &dynamodb.GetItemOutput{Item: maps.Clone(it)}, nil
}

func (s *Store) put(in *dynamodb.PutItemInput, ri reqInfo) (*dynamodb.PutItemOutput, error) {
	s.mu.Lock()
	defer s.mu.Unlock()
	t := s.table(aws.ToString(in.TableName))
	if s.Trace == nil || aws.ToString(in.TableName) != s.LockTable {
		return s.putLocked(in)
	}
	key := keyOf(in.Item, s.KeyName)
	before := maps.Clone(t[key])
	out, err := s.putLocked(in)
	s.trace(ri, Event{Kind: EvWrite, Before: before, After: maps.Clone(t[key]), Item: in.Item, Applied: err == nil})
	return out, err
}

func (s *Store) putLocked(in *dynamodb.PutItemInput) (*dynamodb.PutItemOutput, error) {
	t := s.table(aws.ToString(in.TableName))
	key := keyOf(in.Item, s.KeyName)
	cur := t[key]
	ok, err := evalCondition(aws.ToString(in.ConditionExpression),
		exprCtx{names: in.ExpressionAttributeNames, values: in.ExpressionAttributeValues, item: cur})
	if err != nil {
		return nil, err
	}
	if !ok {
		e := &types.ConditionalCheckFailedException{Message: aws.String("The conditional request failed")}
		if cur != nil && in.ReturnValuesOnConditionCheckFailure == types.ReturnValuesOnConditionCheckFailureAllOld {
			e.Item = maps.Clone(cur)
		}
		return nil, e
	}
	if _, fork := in.Item["fence"]; !fork && aws.ToString(in.TableName) == s.LockTable {
		// Upstream's format: every PutItem on the lock table starts a
		// session (heartbeats and releases are UpdateItems). Number them
		// in order, as a fence would.
		s.Acquisitions = append(s.Acquisitions, Acquisition{OwnerName: keyOf(in.Item, "ownerName"),
			Fence: uint64(len(s.Acquisitions)) + 1, At: time.Now()})
		t[key] = maps.Clone(in.Item)
		return &dynamodb.PutItemOutput{}, nil
	}
	// Spec P2: the store's fence never decreases, and a new session's
	// fence exceeds every earlier one.
	newFence, newVersion := num(in.Item, "fence"), num(in.Item, "version")
	if cur != nil {
		if newFence < num(cur, "fence") {
			s.violate("P2: fence decreased from %d to %d", num(cur, "fence"), newFence)
		}
		if newVersion != num(cur, "version")+1 {
			s.violate("version %d written over %d", newVersion, num(cur, "version"))
		}
	}
	if newFence == newVersion && !boolean(in.Item, "released") {
		for _, a := range s.Acquisitions {
			if a.Fence >= newFence {
				s.violate("P2: acquisition at fence %d after one at %d", newFence, a.Fence)
			}
		}
		s.Acquisitions = append(s.Acquisitions, Acquisition{Owner: num(in.Item, "ownerId"), Fence: newFence, At: time.Now()})
	}
	t[key] = maps.Clone(in.Item)
	return &dynamodb.PutItemOutput{}, nil
}

func (s *Store) transact(in *dynamodb.TransactWriteItemsInput, ri reqInfo) (out *dynamodb.TransactWriteItemsOutput, err error) {
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.Trace != nil && len(in.TransactItems) > 0 && in.TransactItems[0].ConditionCheck != nil {
		cc := in.TransactItems[0].ConditionCheck
		defer func() {
			s.trace(ri, Event{Kind: EvFenced, Applied: err == nil,
				Owner: num(cc.ExpressionAttributeValues, ":o"), Fence: num(cc.ExpressionAttributeValues, ":f"),
				After: maps.Clone(s.table(aws.ToString(cc.TableName))[keyOf(cc.Key, s.KeyName)])})
		}()
	}
	if len(in.TransactItems) == 0 || in.TransactItems[0].ConditionCheck == nil {
		return nil, errors.New("sim: a fenced write starts with a ConditionCheck")
	}
	cc := in.TransactItems[0].ConditionCheck
	cur := s.table(aws.ToString(cc.TableName))[keyOf(cc.Key, s.KeyName)]
	owner := num(cc.ExpressionAttributeValues, ":o")
	fence := num(cc.ExpressionAttributeValues, ":f")
	if cur == nil || num(cur, "ownerId") != owner || num(cur, "fence") != fence || boolean(cur, "released") {
		reasons := []types.CancellationReason{{Code: aws.String("ConditionalCheckFailed")}}
		for range in.TransactItems[1:] {
			reasons = append(reasons, types.CancellationReason{Code: aws.String("None")})
		}
		return nil, &types.TransactionCanceledException{CancellationReasons: reasons}
	}
	for _, it := range in.TransactItems[1:] {
		if it.Put == nil || aws.ToString(it.Put.TableName) == s.LockTable {
			return nil, errors.New("sim: fenced writes are Puts to another table")
		}
		s.table(aws.ToString(it.Put.TableName))[keyOf(it.Put.Item, s.KeyName)] = maps.Clone(it.Put.Item)
	}
	// Spec P3: fenced writes in commit order have non-decreasing fences.
	if n := len(s.FencedWrites); n > 0 && s.FencedWrites[n-1].Fence > fence {
		s.violate("P3: fenced write at fence %d after one at %d", fence, s.FencedWrites[n-1].Fence)
	}
	s.FencedWrites = append(s.FencedWrites, FencedWrite{Owner: owner, Fence: fence, At: time.Now()})
	return &dynamodb.TransactWriteItemsOutput{}, nil
}

// Drain waits for every request still in flight to land or be lost.
func (s *Store) Drain() { s.inflight.Wait() }

// Conn is one client's network path to the store.
type Conn struct {
	// Tag identifies the caller in traced Events.
	Tag any

	s        *Store
	mu       sync.Mutex
	dead     bool
	cutUntil time.Time
}

// Cut partitions the path for d: requests sent meanwhile are lost. The
// client keeps running, and keeps judging its lease by its own clock.
func (c *Conn) Cut(d time.Duration) {
	c.mu.Lock()
	c.cutUntil = time.Now().Add(d)
	c.mu.Unlock()
}

// Connect makes a new path to the store.
func (s *Store) Connect() *Conn { return &Conn{s: s} }

// Kill cuts the path for good: from now on no request is applied, and every
// request waits for its timeout. A killed client is indistinguishable, to
// the others, from a crashed one.
func (c *Conn) Kill() {
	c.mu.Lock()
	c.dead = true
	c.mu.Unlock()
}

func (c *Conn) isDead() bool {
	c.mu.Lock()
	defer c.mu.Unlock()
	return c.dead || time.Now().Before(c.cutUntil)
}

type plan struct {
	throttle         bool
	there, back      time.Duration
	lose, loseAnswer bool
	reset            bool
	duplicate        bool
	again            time.Duration
}

func (c *Conn) plan(op string, write bool) plan {
	s := c.s
	s.mu.Lock()
	defer s.mu.Unlock()
	s.Requests[op]++
	f := s.faults
	p := plan{there: s.latency(f.MaxLatency), back: s.latency(f.MaxLatency)}
	if (write && s.coin(f.ThrottleWrites)) || (!write && s.coin(f.ThrottleReads)) {
		p.throttle = true
		return p
	}
	c.mu.Lock()
	cut := time.Now().Before(c.cutUntil)
	c.mu.Unlock()
	if s.coin(f.LateProb) {
		p.there += s.latency(f.LateBy)
	}
	if s.coin(f.SlowAnswer) {
		p.back += s.latency(f.SlowAnswerBy)
	}
	p.lose = cut || s.coin(f.LoseRequest)
	p.loseAnswer = s.coin(f.LoseResponse)
	p.reset = write && s.coin(f.ResetAfterApply)
	if s.coin(f.Duplicate) {
		p.duplicate, p.again = true, s.latency(f.MaxLatency)
	}
	return p
}

// call sends one request: apply runs at the store, at most twice, at the
// times the plan says, whatever the client's context does; the client sees
// the answer unless it is lost or the context ends first.
func call[T any](ctx context.Context, c *Conn, op string, write bool, apply func(reqInfo) (T, error)) (T, error) {
	p := c.plan(op, write)
	c.s.mu.Lock()
	c.s.nextReq++
	id := c.s.nextReq
	c.s.mu.Unlock()
	if p.throttle {
		var zero T
		t := time.NewTimer(p.there + p.back)
		defer t.Stop()
		select {
		case <-t.C:
			return zero, &smithy.GenericAPIError{Code: "ThrottlingException", Message: "Rate exceeded"}
		case <-ctx.Done():
			return zero, &timeoutError{ctx.Err()}
		}
	}
	type answer struct {
		out     T
		err     error
		attempt int
	}
	done := make(chan answer, 1)
	c.s.inflight.Go(func() {
		time.Sleep(p.there)
		if p.lose || c.isDead() {
			return
		}
		attempt := 1
		out, err := apply(reqInfo{c, id, attempt})
		if p.duplicate {
			time.Sleep(p.again)
			attempt = 2
			out, err = apply(reqInfo{c, id, attempt})
		}
		if p.loseAnswer {
			return
		}
		time.Sleep(p.back)
		if p.reset {
			var zero T
			out, err = zero, errors.New("sim: connection reset by peer")
		}
		done <- answer{out, err, attempt}
	})
	// A caller without a deadline (upstream's client sets none) still gets
	// an answer eventually: the SDK's HTTP client gives up on a lost
	// response after its own timeout, modelled as 5 s.
	if _, ok := ctx.Deadline(); !ok {
		var cancel context.CancelFunc
		ctx, cancel = context.WithTimeout(ctx, 5*time.Second)
		defer cancel()
	}
	select {
	case a := <-done:
		if c.s.Trace != nil && op == "GetItem" && a.err == nil {
			c.s.Trace(Event{Kind: EvReply, Tag: c.Tag, Req: id, Attempt: a.attempt, At: time.Now()})
		}
		return a.out, a.err
	case <-ctx.Done():
		var zero T
		return zero, &timeoutError{ctx.Err()}
	}
}

// timeoutError is what the SDK reports for a request whose answer did not
// arrive in time.
type timeoutError struct{ err error }

func (e *timeoutError) Error() string { return "sim: request timed out: " + e.err.Error() }
func (e *timeoutError) Unwrap() error { return e.err }

// GetItem implements the lock client's DynamoDBClient.
func (c *Conn) GetItem(ctx context.Context, in *dynamodb.GetItemInput, _ ...func(*dynamodb.Options)) (*dynamodb.GetItemOutput, error) {
	return call(ctx, c, "GetItem", false, func(ri reqInfo) (*dynamodb.GetItemOutput, error) { return c.s.get(in, ri) })
}

// PutItem implements the lock client's DynamoDBClient.
func (c *Conn) PutItem(ctx context.Context, in *dynamodb.PutItemInput, _ ...func(*dynamodb.Options)) (*dynamodb.PutItemOutput, error) {
	return call(ctx, c, "PutItem", true, func(ri reqInfo) (*dynamodb.PutItemOutput, error) { return c.s.put(in, ri) })
}

// TransactWriteItems implements the lock client's TransactionalDynamoDBClient.
func (c *Conn) TransactWriteItems(ctx context.Context, in *dynamodb.TransactWriteItemsInput, _ ...func(*dynamodb.Options)) (*dynamodb.TransactWriteItemsOutput, error) {
	return call(ctx, c, "TransactWriteItems", true, func(ri reqInfo) (*dynamodb.TransactWriteItemsOutput, error) { return c.s.transact(in, ri) })
}

// UpdateItem is used only by upstream dynamolock (heartbeats, releases).
func (c *Conn) UpdateItem(ctx context.Context, in *dynamodb.UpdateItemInput, _ ...func(*dynamodb.Options)) (*dynamodb.UpdateItemOutput, error) {
	return call(ctx, c, "UpdateItem", true, func(reqInfo) (*dynamodb.UpdateItemOutput, error) { return c.s.update(in) })
}

// DeleteItem is used only by upstream dynamolock (delete on release).
func (c *Conn) DeleteItem(ctx context.Context, in *dynamodb.DeleteItemInput, _ ...func(*dynamodb.Options)) (*dynamodb.DeleteItemOutput, error) {
	return call(ctx, c, "DeleteItem", true, func(reqInfo) (*dynamodb.DeleteItemOutput, error) { return c.s.delete(in) })
}

func (s *Store) conditionFailed(cur map[string]types.AttributeValue, rv types.ReturnValuesOnConditionCheckFailure) error {
	e := &types.ConditionalCheckFailedException{Message: aws.String("The conditional request failed")}
	if cur != nil && rv == types.ReturnValuesOnConditionCheckFailureAllOld {
		e.Item = maps.Clone(cur)
	}
	return e
}

func (s *Store) update(in *dynamodb.UpdateItemInput) (*dynamodb.UpdateItemOutput, error) {
	s.mu.Lock()
	defer s.mu.Unlock()
	t := s.table(aws.ToString(in.TableName))
	key := keyOf(in.Key, s.KeyName)
	cur := t[key]
	ctx := exprCtx{names: in.ExpressionAttributeNames, values: in.ExpressionAttributeValues, item: cur}
	ok, err := evalCondition(aws.ToString(in.ConditionExpression), ctx)
	if err != nil {
		return nil, err
	}
	if !ok {
		return nil, s.conditionFailed(cur, in.ReturnValuesOnConditionCheckFailure)
	}
	next := maps.Clone(cur)
	if next == nil {
		next = maps.Clone(in.Key)
	}
	if err := applyUpdate(aws.ToString(in.UpdateExpression), ctx, next); err != nil {
		return nil, err
	}
	t[key] = next
	return &dynamodb.UpdateItemOutput{}, nil
}

func (s *Store) delete(in *dynamodb.DeleteItemInput) (*dynamodb.DeleteItemOutput, error) {
	s.mu.Lock()
	defer s.mu.Unlock()
	t := s.table(aws.ToString(in.TableName))
	key := keyOf(in.Key, s.KeyName)
	cur := t[key]
	ok, err := evalCondition(aws.ToString(in.ConditionExpression),
		exprCtx{names: in.ExpressionAttributeNames, values: in.ExpressionAttributeValues, item: cur})
	if err != nil {
		return nil, err
	}
	if !ok {
		return nil, s.conditionFailed(cur, in.ReturnValuesOnConditionCheckFailure)
	}
	delete(t, key)
	return &dynamodb.DeleteItemOutput{}, nil
}

// CreateTable is a no-op: tables exist on first use.
func (c *Conn) CreateTable(context.Context, *dynamodb.CreateTableInput, ...func(*dynamodb.Options)) (*dynamodb.CreateTableOutput, error) {
	return &dynamodb.CreateTableOutput{}, nil
}
