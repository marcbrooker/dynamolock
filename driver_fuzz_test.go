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

// Fuzzing of the driver's handling of store answers (docs/spec.md P2, P3,
// P8, P10; docs/simulation.md). Two clients drive the public API against the
// linearizable simulated store (internal/sim) through a fuzzNet, whose
// answers the fuzz input controls, one request at a time. Each run is a
// testing/synctest bubble, so delays cost nothing.
//
//	go test -run '^$' -fuzz=FuzzDriverNetwork -fuzztime=5m -parallel 8 .
//	go test -run '^$' -fuzz=FuzzDriverStore   -fuzztime=5m -parallel 8 .
//
// FuzzDriverNetwork controls the network and SDK layer: whether a request
// reaches the store, when, and what the client sees (success, throttling,
// 5xx, a timeout, a fatal error, a ConditionalCheckFailed that did not come
// from this write, with the item the store really held or held before). The
// store's own answers stay true, so P1, P2, P3, P8 and the retry budget are
// checked. FuzzDriverStore also lets the store return malformed items (to a
// GetItem or in a ConditionalCheckFailed) and can start with a malformed item
// in the table; there the oracle is P10: the driver fails closed.

import (
	"context"
	"errors"
	"fmt"
	"math/rand/v2"
	"strconv"
	"sync"
	"sync/atomic"
	"testing"
	"testing/synctest"
	"time"

	"cirello.io/dynamolock/v5/internal/sim"
	"github.com/aws/aws-sdk-go-v2/aws"
	"github.com/aws/aws-sdk-go-v2/service/dynamodb"
	"github.com/aws/aws-sdk-go-v2/service/dynamodb/types"
	"github.com/aws/smithy-go"
)

const fuzzKey = "the-lock"

// acquireTag marks the context of one AcquireLock call, so that a fuzzNet can
// tell which call a malformed answer was delivered to (the context's values
// reach the DynamoDB client).
type acquireTag struct{ malformed atomic.Int32 }

type acquireTagKey struct{}

// fuzzNet is one client's path to the store. Each request takes a byte from
// script (an exhausted script means a plain pass) and the byte decides its
// fate; see decide.
type fuzzNet struct {
	*sim.Conn
	store       *sim.Store
	adversarial bool // the store may also answer with malformed items

	mu     sync.Mutex
	script []byte
	pos    int
	last   map[string]types.AttributeValue // the item before the previous request

	bg       sync.WaitGroup // requests that reach the store after the client gave up
	sent     atomic.Int64
	answered atomic.Int64 // requests answered with success or a ConditionalCheckFailed
	checker  *Client      // decodes items, to tell malformed ones
}

func (n *fuzzNet) take() byte {
	n.mu.Lock()
	defer n.mu.Unlock()
	if n.pos >= len(n.script) {
		return 0
	}
	b := n.script[n.pos]
	n.pos++
	return b
}

// fate is what happens to one request.
type fate struct {
	delay time.Duration // before the request reaches the store (or the answer is made up)
	apply bool          // the request reaches the store
	twice bool          // ... twice
	hang  bool          // the answer never arrives
	fail  error         // the answer is this error
	item  map[string]types.AttributeValue
	ccf   bool // the answer is a ConditionalCheckFailed carrying item (nothing applied)
	bad   bool // item is malformed
	read  bool // the answer to a GetItem is item
}

var apiErrors = []string{
	"ThrottlingException", "InternalServerError", "ServiceUnavailable",
	"ProvisionedThroughputExceededException", "RequestLimitExceeded",
	"TransactionConflictException", "SomethingNew",
}

// answerError is the error the SDK reports for a request that failed (not
// fatal), or a fatal one when fatal is set.
func answerError(arg byte, fatal bool) error {
	if fatal {
		return &smithy.GenericAPIError{Code: []string{"AccessDeniedException", "ValidationException",
			"ResourceNotFoundException", "UnrecognizedClientException"}[arg%4], Message: "fuzz"}
	}
	switch arg % 10 {
	case 7:
		return errors.New("read tcp: connection reset by peer")
	case 8:
		return &smithy.OperationError{ServiceID: "DynamoDB", OperationName: "PutItem",
			Err: &smithy.GenericAPIError{Code: "InternalServerError", Message: "fuzz"}}
	case 9:
		return &types.TransactionCanceledException{CancellationReasons: []types.CancellationReason{{Code: aws.String("TransactionConflict")}}}
	}
	return &smithy.GenericAPIError{Code: apiErrors[arg%10%byte(len(apiErrors))], Message: "fuzz"}
}

func delayOf(arg byte) time.Duration {
	return time.Duration(arg) * time.Duration(arg) * 10 * time.Millisecond
}

// decide reads one request's fate from the script. write is true for PutItem
// and TransactWriteItems.
func (n *fuzzNet) decide(write bool) fate {
	b := n.take()
	kind, arg := (b>>4)%10, b&15
	f := fate{apply: true}
	switch kind {
	case 0: // pass
	case 1: // pass, slowly
		f.delay = delayOf(arg)
	case 2: // the request lands late, perhaps after the client gave up
		f.delay = time.Duration(arg) * 200 * time.Millisecond
	case 3: // applied, but the client sees an error
		f.fail = answerError(arg, false)
	case 4: // not applied: the error comes back
		f.apply, f.fail, f.delay = false, answerError(arg, false), delayOf(arg%4)
	case 5: // fatal, not applied
		f.apply, f.fail = false, answerError(arg, true)
	case 6: // an answer the store did not give for this request
		f = n.itemAnswer(arg, f)
		f.ccf = write
	case 7: // applied twice
		f.twice = true
	case 8: // applied, then the answer never arrives
		f.hang = true
	case 9: // never arrives, not applied
		f.apply, f.hang = false, true
	}
	return f
}

// itemAnswer makes the answer of kind 6: an item the store did not return for
// this request. Without adversarial, it is an item the store really held:
// now or at the previous request, or none.
func (n *fuzzNet) itemAnswer(arg byte, f fate) fate {
	f.apply = false
	f.read = true
	cur := n.store.Item(fuzzKey)
	n.mu.Lock()
	prev := n.last
	n.last = cur
	n.mu.Unlock()
	switch {
	case arg < 4 || !n.adversarial && arg >= 8:
		f.item = cur
	case arg < 6 || !n.adversarial:
		f.item = prev
	default:
		f.item = malform(cur, arg)
	}
	if f.item != nil {
		if _, err := n.checker.decode(f.item); err != nil {
			f.bad = true
		} else if n.adversarial && arg >= 6 {
			// Well formed but not what the store holds: a lie that could
			// let a client act on a lease the store still honours. The
			// store here is adversarial only by being malformed.
			f.item = cur
		}
	}
	return f
}

// malform breaks one thing in a copy of base (or in a plausible item, if
// there is none), chosen by m. Some choices are still well formed.
func malform(base map[string]types.AttributeValue, m byte) map[string]types.AttributeValue {
	it := map[string]types.AttributeValue{
		"key": &types.AttributeValueMemberS{Value: fuzzKey}, attrOwnerID: numAttr(9), attrFence: numAttr(3),
		attrVersion: numAttr(3), attrLeaseMs: numAttr(3000), attrReleased: &types.AttributeValueMemberBOOL{Value: false},
		attrWriter: numAttr(5),
	}
	if base != nil {
		it = map[string]types.AttributeValue{}
		for k, v := range base {
			it[k] = v
		}
	}
	str := func(s string) types.AttributeValue { return &types.AttributeValueMemberS{Value: s} }
	num := func(s string) types.AttributeValue { return &types.AttributeValueMemberN{Value: s} }
	switch m % 24 {
	case 0:
		delete(it, attrOwnerID)
	case 1:
		delete(it, attrFence)
	case 2:
		delete(it, attrVersion)
	case 3:
		delete(it, attrLeaseMs)
	case 4:
		delete(it, attrReleased)
	case 5:
		delete(it, attrWriter)
	case 6: // fence > version
		it[attrFence], it[attrVersion] = num("9"), num("3")
	case 7:
		it[attrOwnerID] = str("7")
	case 8:
		it[attrVersion] = num("9223372036854775808")
	case 9:
		it[attrLeaseMs] = num("0")
	case 10:
		it[attrReleased] = num("1")
	case 11:
		it[attrData] = str("x")
	case 12:
		it = map[string]types.AttributeValue{}
	case 13:
		it[attrFence] = num("-1")
	case 14:
		it[attrVersion] = num("1e3")
	case 15:
		it[attrOwnerName] = num("4")
	case 16:
		it[attrWriter] = num("9223372036854775807")
		it[attrVersion] = num("9223372036854775807")
		it[attrFence] = num("9223372036854775807")
	case 17:
		it["extra"] = &types.AttributeValueMemberL{Value: []types.AttributeValue{str("a")}}
	case 18:
		it[attrOwnerID] = &types.AttributeValueMemberNULL{Value: true}
	case 19:
		it[attrFence] = num("0")
	case 20:
		it[attrLeaseMs] = num("99999999999999999999999")
	case 21:
		it[attrReleased] = &types.AttributeValueMemberBOOL{Value: true}
	case 22:
		it[attrVersion] = num("0")
	}
	return it
}

// do runs one request: the fate decides whether call reaches the store (it
// does, whatever the client's context says about the answer, as a request
// the SDK sent can land after the client gave up) and what the client sees.
func do[T any](ctx context.Context, n *fuzzNet, f fate, synthetic func() (T, error), call func() (T, error)) (T, error) {
	var zero T
	n.sent.Add(1)
	sleep := func(d time.Duration) error {
		if d <= 0 {
			return ctx.Err()
		}
		t := time.NewTimer(d)
		defer t.Stop()
		select {
		case <-t.C:
			return nil
		case <-ctx.Done():
			return ctx.Err()
		}
	}
	if !f.apply {
		if err := sleep(f.delay); err != nil {
			return zero, err
		}
		switch {
		case f.hang:
			<-ctx.Done()
			return zero, ctx.Err()
		case f.item != nil || f.ccf || f.read:
			return synthetic()
		}
		return zero, f.fail
	}
	type result struct {
		out T
		err error
	}
	done := make(chan result, 1)
	n.bg.Go(func() {
		time.Sleep(f.delay)
		out, err := call()
		if f.twice {
			out, err = call()
		}
		done <- result{out, err}
	})
	select {
	case r := <-done:
		switch {
		case f.hang:
			<-ctx.Done()
			return zero, ctx.Err()
		case f.fail != nil:
			return zero, f.fail
		}
		return r.out, r.err
	case <-ctx.Done():
		return zero, ctx.Err()
	}
}

func (n *fuzzNet) GetItem(ctx context.Context, in *dynamodb.GetItemInput, o ...func(*dynamodb.Options)) (*dynamodb.GetItemOutput, error) {
	f := n.decide(false)
	out, err := do(ctx, n, f,
		func() (*dynamodb.GetItemOutput, error) { return &dynamodb.GetItemOutput{Item: f.item}, nil },
		func() (*dynamodb.GetItemOutput, error) { return n.Conn.GetItem(context.Background(), in, o...) })
	if err == nil {
		n.answered.Add(1)
		if f.bad && out != nil && f.item != nil && f.read && !f.apply {
			n.noteMalformed(ctx)
		}
	}
	return out, err
}

func (n *fuzzNet) noteMalformed(ctx context.Context) {
	if tag, ok := ctx.Value(acquireTagKey{}).(*acquireTag); ok {
		tag.malformed.Add(1)
	}
}

func (n *fuzzNet) PutItem(ctx context.Context, in *dynamodb.PutItemInput, o ...func(*dynamodb.Options)) (*dynamodb.PutItemOutput, error) {
	f := n.decide(true)
	out, err := do(ctx, n, f,
		func() (*dynamodb.PutItemOutput, error) {
			return nil, &types.ConditionalCheckFailedException{Message: aws.String("fuzz"), Item: f.item}
		},
		func() (*dynamodb.PutItemOutput, error) { return n.Conn.PutItem(context.Background(), in, o...) })
	var ccf *types.ConditionalCheckFailedException
	switch {
	case err == nil:
		n.answered.Add(1)
	case errors.As(err, &ccf):
		n.answered.Add(1)
		if f.bad && !f.apply {
			n.noteMalformed(ctx)
		}
	}
	return out, err
}

func (n *fuzzNet) TransactWriteItems(ctx context.Context, in *dynamodb.TransactWriteItemsInput, o ...func(*dynamodb.Options)) (*dynamodb.TransactWriteItemsOutput, error) {
	f := n.decide(true)
	out, err := do(ctx, n, f,
		func() (*dynamodb.TransactWriteItemsOutput, error) { return nil, answerError(0, false) },
		func() (*dynamodb.TransactWriteItemsOutput, error) {
			return n.Conn.TransactWriteItems(context.Background(), in, o...)
		})
	var tce *types.TransactionCanceledException
	if err == nil || errors.As(err, &tce) {
		n.answered.Add(1)
	}
	return out, err
}

// fuzzRun is one run's collected facts.
type fuzzRun struct {
	mu       sync.Mutex
	errs     []string
	actions  []action
	acquired []action
}

func (r *fuzzRun) fail(format string, args ...any) {
	r.mu.Lock()
	r.errs = append(r.errs, fmt.Sprintf(format, args...))
	r.mu.Unlock()
}

// fuzzConfigs are valid client configurations: lease, heartbeat period, pause bound, clock rate error.
var fuzzConfigs = []struct {
	lease, heartbeat, pause time.Duration
	ppm                     uint64
}{
	{3 * time.Second, time.Second, 100 * time.Millisecond, 50000},
	{2 * time.Second, 500 * time.Millisecond, 50 * time.Millisecond, 1000},
	{10 * time.Second, 2 * time.Second, 500 * time.Millisecond, 100000},
	{3 * time.Second, 100 * time.Millisecond, 100 * time.Millisecond, 50000},
}

// fuzzClient runs one client's ops against its net.
func fuzzClient(t *testing.T, r *fuzzRun, store *sim.Store, n *fuzzNet, slot int, cfgByte byte, ops []byte, adv bool, seeded bool) {
	cfg := fuzzConfigs[int(cfgByte)%len(fuzzConfigs)]
	origin := time.Now()
	clk := func() time.Duration { return time.Since(origin) }
	rng := rand.New(rand.NewPCG(uint64(cfgByte), uint64(slot)+1))
	var nmu sync.Mutex
	nonce := func() uint64 {
		nmu.Lock()
		defer nmu.Unlock()
		return rng.Uint64() >> 1
	}
	owner := uint64(1000 + slot)
	c, err := New(n, "locks", WithLeaseDuration(cfg.lease), WithHeartbeatPeriod(cfg.heartbeat),
		WithMaxPause(cfg.pause), WithMaxClockRateError(cfg.ppm),
		withStepTrace(busyLoopWatchdog(nil)), withClock(clk, owner, nonce))
	if err != nil {
		t.Fatal(err)
	}
	n.checker = c
	var locks []*Lock
	var cur *Lock
	var curFence uint64 // the fence AcquireLock reported for cur
	closed := false
	// Bounds, in simulated time. A session call waits for the session's
	// current request, then runs its own; each is bounded by the lease.
	sessionBound := 2*cfg.lease + 4*c.rpcTimeout + 50*time.Millisecond
	expiredAfterEnd := func(what string, l *Lock) {
		if l != nil && l.isEnded() && !l.IsExpired() {
			r.fail("%s: session ended but IsExpired is false", what)
		}
	}
	for _, b := range ops {
		if closed {
			break
		}
		arg := time.Duration(b >> 4)
		start := time.Now()
		switch b % 8 {
		case 0: // AcquireLock
			wait := arg * 400 * time.Millisecond
			opts := []AcquireLockOption{WithAdditionalTimeToWaitForLock(wait + time.Millisecond)}
			if arg%3 == 0 {
				opts = append(opts, FailIfLocked())
			}
			tag := &acquireTag{}
			ctx := context.WithValue(context.Background(), acquireTagKey{}, tag)
			l, err := c.AcquireLock(ctx, fuzzKey, opts...)
			bound := cfg.lease + wait + time.Millisecond + c.rpcTimeout + 5*time.Millisecond
			if took := time.Since(start); took > bound {
				r.fail("P8: AcquireLock took %s, bound %s", took, bound)
			}
			if err != nil {
				var lng *LockNotGrantedError
				var de *DecodeError
				var lme *LeaseMismatchError
				switch {
				case errors.As(err, &de), errors.As(err, &lng), errors.As(err, &lme), isFatal(err), errors.Is(err, context.DeadlineExceeded):
				default:
					r.fail("AcquireLock: unexpected error %T %v", err, err)
				}
				if tag.malformed.Load() > 0 && !errors.As(err, &de) {
					r.fail("P10: a malformed item was delivered, AcquireLock returned %T %v, not a DecodeError", err, err)
				}
				break
			}
			if tag.malformed.Load() > 0 {
				r.fail("P10: a malformed item was delivered and AcquireLock acquired fence %d", l.Fence())
			}
			if seeded {
				r.fail("P10: AcquireLock acquired over a malformed item")
			}
			fence := l.Fence()
			r.mu.Lock()
			r.acquired = append(r.acquired, action{owner: owner, fence: fence, at: time.Now()})
			r.mu.Unlock()
			locks = append(locks, l)
			cur, curFence = l, fence
		case 1:
			time.Sleep(arg * 100 * time.Millisecond)
		case 2: // act if the lease is valid
			if cur != nil && !cur.IsExpired() {
				fence := curFence
				time.Sleep(time.Duration(arg) * cfg.pause / 15)
				r.mu.Lock()
				r.actions = append(r.actions, action{owner: owner, fence: fence, at: time.Now()})
				r.mu.Unlock()
			}
			expiredAfterEnd("act", cur)
		case 3: // heartbeat
			if cur != nil {
				err := c.SendHeartbeat(context.Background(), cur)
				if took := time.Since(start); took > sessionBound {
					r.fail("P8: SendHeartbeat took %s, bound %s", took, sessionBound)
				}
				if err != nil && isFatal(err) && !cur.IsExpired() {
					r.fail("IsExpired is false after a fatal heartbeat error %v", err)
				}
				expiredAfterEnd("heartbeat", cur)
			}
		case 4: // release
			if cur != nil {
				_, err := c.ReleaseLock(context.Background(), cur)
				if took := time.Since(start); took > sessionBound {
					r.fail("P8: ReleaseLock took %s, bound %s", took, sessionBound)
				}
				if (err == nil || errors.Is(err, ErrNotReleased)) && !cur.IsExpired() {
					r.fail("IsExpired is false after ReleaseLock returned %v", err)
				}
				if err != nil && isFatal(err) && !cur.IsExpired() {
					r.fail("IsExpired is false after a fatal release error %v", err)
				}
			}
		case 5: // fenced write
			if cur != nil {
				_, err := c.FencedWrite(context.Background(), cur, []types.TransactWriteItem{{Put: &types.Put{
					TableName: aws.String("data"),
					Item: map[string]types.AttributeValue{
						"key":   &types.AttributeValueMemberS{Value: fuzzKey},
						"fence": &types.AttributeValueMemberN{Value: strconv.FormatUint(curFence, 10)},
					},
				}}})
				if took, bound := time.Since(start), c.rpcTimeout+5*time.Millisecond; took > bound {
					r.fail("P8: FencedWrite took %s, bound %s", took, bound)
				}
				_ = err
			}
		case 6: // read
			tag := &acquireTag{}
			ctx := context.WithValue(context.Background(), acquireTagKey{}, tag)
			_, err := c.Get(ctx, fuzzKey)
			if took, bound := time.Since(start), c.rpcTimeout+5*time.Millisecond; took > bound {
				r.fail("P8: Get took %s, bound %s", took, bound)
			}
			var de *DecodeError
			if tag.malformed.Load() > 0 && !errors.As(err, &de) {
				r.fail("P10: Get delivered a malformed item and returned %v", err)
			}
		case 7: // close
			err := c.Close(context.Background())
			if took := time.Since(start); took > sessionBound*time.Duration(len(locks)+1) {
				r.fail("P8: Close took %s with %d sessions", took, len(locks))
			}
			if !errors.Is(err, ErrClientClosed) {
				for _, l := range locks {
					if !l.IsExpired() {
						r.fail("IsExpired is false after Close returned %v", err)
					}
				}
			}
			closed = true
		}
	}
	if !closed {
		_ = c.Close(context.Background())
		for _, l := range locks {
			if !l.IsExpired() {
				r.fail("IsExpired is false after Close")
			}
		}
	}
	// Retries are bounded by the token bucket (retry.go): a fast retry
	// costs a token (ten to start, a tenth per answer), a slow one waits
	// half a poll. Each paced retry can come with one unpaced read that
	// resolves an unknown write, so the token part is counted twice; the
	// slow part is a send per half poll for each of the two loops, plus a
	// few sends per op.
	elapsed := time.Since(origin)
	poll := max(cfg.heartbeat, 100*time.Millisecond)
	slow := int64(elapsed/(poll/2)) + 1
	limit := 4 + 2*(10+n.answered.Load()/10) + 4*int64(len(ops)) + 4*slow
	if sent := n.sent.Load(); sent > limit {
		r.fail("retries: %d requests in %s (poll %s), %d answered, limit %d", sent, elapsed, poll, n.answered.Load(), limit)
	}
}

// fuzzWorld runs two clients with the given ops and networks and returns the
// violations. seed, if not empty, becomes the item in the table at the start.
func fuzzWorld(t *testing.T, adv bool, cfgByte byte, seedItem []byte, ops, nets [2][]byte) []string {
	var out []string
	synctest.Test(t, func(t *testing.T) {
		store := sim.NewStore(uint64(cfgByte)+1, "locks", "key", sim.Faults{MaxLatency: 2 * time.Millisecond})
		seeded := false
		baseline := 0
		if len(seedItem) > 0 {
			it := malform(nil, seedItem[0])
			it["key"] = &types.AttributeValueMemberS{Value: fuzzKey}
			if _, err := store.Connect().PutItem(context.Background(), &dynamodb.PutItemInput{
				TableName: aws.String("locks"), Item: it}); err != nil {
				t.Fatal(err)
			}
			baseline = len(store.Acquisitions)
			_, derr := (&Client{partitionKeyName: "key"}).decode(it)
			seeded = derr != nil
		}
		r := &fuzzRun{}
		var nets2 []*fuzzNet
		var wg sync.WaitGroup
		for i := range 2 {
			n := &fuzzNet{Conn: store.Connect(), store: store, adversarial: adv, script: nets[i]}
			nets2 = append(nets2, n)
			wg.Go(func() { fuzzClient(t, r, store, n, i, cfgByte, ops[i], adv, seeded) })
		}
		wg.Wait()
		for _, n := range nets2 {
			n.bg.Wait()
		}
		store.Drain()
		out = append(out, store.Violations...)
		out = append(out, r.errs...)
		if n := len(store.Acquisitions) - baseline; seeded && n > 0 {
			out = append(out, fmt.Sprintf("P10: %d acquisitions applied over a malformed item", n))
		}
		if !seeded {
			out = append(out, checkP1(store, &simLog{actions: r.actions})...)
			out = append(out, checkFences(store, &simLog{acquired: r.acquired})...)
		}
	})
	return out
}

func fuzzCheck(t *testing.T, v []string) {
	t.Helper()
	for i, s := range v {
		if i == 10 {
			t.Errorf("... %d more", len(v)-10)
			break
		}
		t.Error(s)
	}
}

// Seeds: ops and nets are bytes; an op is kind (low 3 bits: acquire, sleep,
// act, heartbeat, release, fenced write, get, close) and an argument (high
// nibble); a net byte is a fate kind (high nibble: pass, slow, late, applied
// then error, error, fatal, made-up answer, twice, applied then hang, hang)
// and an argument.
func fuzzSeeds(f *testing.F, withSeed bool) {
	acq, sleep, act, hb, rel, fw, get, cls := byte(0), byte(1), byte(2), byte(3), byte(4), byte(5), byte(6), byte(7)
	happy := []byte{acq | 5<<4, act, sleep | 15<<4, hb, fw, act, rel, cls}
	rival := []byte{sleep | 2<<4, acq | 15<<4, act, fw, sleep | 15<<4, rel, cls}
	add := func(o1, o2, n1, n2 []byte, cfg byte, seed []byte) {
		if withSeed {
			f.Add(o1, o2, n1, n2, cfg, seed)
		} else {
			f.Add(o1, o2, n1, n2, cfg)
		}
	}
	none := []byte(nil)
	add(happy, rival, none, none, 0, none)
	// A write applied whose answer is an error, then a throttle, then a timeout.
	add(happy, rival, []byte{0x30, 0x40, 0x80, 0x31}, []byte{0x20, 0x00, 0x91}, 0, none)
	// Writes landing late, past the RPC timeout.
	add(happy, rival, []byte{0x2f, 0x2f, 0x2a, 0x1f}, []byte{0x2f, 0x28}, 1, none)
	// Fatal errors on the first read and on heartbeats.
	add(happy, rival, []byte{0x00, 0x00, 0x53, 0x00}, []byte{0x51}, 2, none)
	add(happy, rival, []byte{0x00, 0x00, 0x00, 0x52, 0x52}, []byte{0x00, 0x50}, 3, none)
	// Made-up conflicts: the real item, an earlier item, no item.
	add(happy, rival, []byte{0x00, 0x60, 0x65, 0x68, 0x61}, []byte{0x66, 0x62, 0x60}, 0, none)
	// Duplicates, and applied-then-hang.
	add(happy, rival, []byte{0x70, 0x80, 0x70, 0x80, 0x70}, []byte{0x80, 0x70}, 1, none)
	// Everything failing: throttling for both.
	add([]byte{acq | 15<<4, sleep, hb, rel, cls}, []byte{acq | 15<<4, hb, cls},
		[]byte{0x40, 0x40, 0x40, 0x40, 0x40, 0x40, 0x40, 0x40, 0x40, 0x40, 0x40, 0x40, 0x40, 0x40, 0x40, 0x40, 0x40, 0x40, 0x40, 0x40},
		[]byte{0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90}, 0, none)
	if withSeed {
		// A malformed item in the table, or in answers, every kind.
		for m := byte(0); m < 24; m++ {
			add([]byte{acq | 15<<4, get, cls}, []byte{acq | 15<<4, act, cls}, []byte{0x00, 0x60 | (6 + m%10)}, none, 0, []byte{m})
		}
		add(happy, rival, []byte{0x00, 0x66, 0x67, 0x66, 0x66, 0x66}, []byte{0x00, 0x68, 0x69}, 0, none)
	}
}

func FuzzDriverNetwork(f *testing.F) {
	fuzzSeeds(f, false)
	f.Fuzz(func(t *testing.T, ops1, ops2, net1, net2 []byte, cfg byte) {
		fuzzCheck(t, fuzzWorld(t, false, cfg, nil, [2][]byte{ops1, ops2}, [2][]byte{net1, net2}))
	})
}

func FuzzDriverStore(f *testing.F) {
	fuzzSeeds(f, true)
	f.Fuzz(func(t *testing.T, ops1, ops2, net1, net2 []byte, cfg byte, seed []byte) {
		fuzzCheck(t, fuzzWorld(t, true, cfg, seed, [2][]byte{ops1, ops2}, [2][]byte{net1, net2}))
	})
}
