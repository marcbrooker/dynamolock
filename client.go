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
	"io"
	"log"
	"maps"
	"strconv"
	"sync"
	"time"

	"cirello.io/dynamolock/v5/internal/core"
	internalsync "cirello.io/dynamolock/v5/internal/sync"
	"github.com/aws/aws-sdk-go-v2/service/dynamodb"
	"github.com/aws/aws-sdk-go-v2/service/dynamodb/types"
)

// Logger defines the minimum desired logger interface for the lock client.
type Logger interface {
	Println(v ...any)
}

// ContextLogger defines a logger interface that can be used to pass extra information to the implementation.
// For example, if you use zap, you may have extra fields you want to add to the log line. You
// can add those extra fields to the parent context of calls like AcquireLock, and then retrieve them in
// your implementation of ContextLogger.
type ContextLogger interface {
	Println(ctx context.Context, v ...any)
}

type contextLoggerAdapter struct {
	logger Logger
}

func (cla *contextLoggerAdapter) Println(_ context.Context, v ...any) {
	cla.logger.Println(v...)
}

// Client is a dynamoDB based distributed lock client.
//
// Every decision of the lock protocol is made by the verified core
// (internal/core, docs/spec.md section 3); the client reads the clock, draws
// nonces, applies timeouts, sends requests and turns their results into the
// core's events.
type Client struct {
	dynamoDB DynamoDBClient

	tableName        string
	partitionKeyName string
	sortKeyName      string
	sortKeyValue     string

	leaseDuration   time.Duration
	heartbeatPeriod time.Duration
	maxPause        time.Duration
	clockPPM        uint64
	rpcTimeout      time.Duration
	retryBackoff    time.Duration
	ownerName       string
	budget          *retryBudget

	// Derived in New.
	owner    uint64
	cfg      core.Config
	leaseMs  uint64
	clock    clock
	newNonce func() uint64

	// stepTrace, if set, sees every core step (monitor_test.go). It is a
	// test hook: nil, and one nil check per step, in production.
	stepTrace func(me uint64, s core.State, ev core.Event, now, nonce uint64, r core.Result)

	// The sessions holding a lock. A client may hold several sessions on one
	// key, each acquired like another client's: the core tells sessions
	// apart by fence and nonce, not by owner id (docs/spec.md 1.1).
	locks internalsync.Map[*Lock, struct{}]

	logger ContextLogger

	mu        sync.RWMutex
	closeOnce sync.Once
	closed    bool
}

const (
	defaultPartitionKeyName = "key"
	defaultLeaseDuration    = 20 * time.Second
	defaultHeartbeatPeriod  = 5 * time.Second
	defaultMaxPause         = 2 * time.Second
	defaultClockPPM         = 1000
	defaultAdditionalWait   = 1 * time.Second
	defaultRetryWait        = 100 * time.Millisecond
	maxLease                = time.Duration(core.MaxLeaseMs) * time.Millisecond
)

// ceilMillis is d in whole milliseconds, rounded up.
func ceilMillis(d time.Duration) uint64 {
	return uint64((d + time.Millisecond - 1) / time.Millisecond)
}

// New creates a new dynamoDB based distributed lock client. It rejects a
// configuration for which no safe hold window exists, or whose heartbeats
// cannot renew the lease before it lapses (docs/spec.md section 4).
func New(dynamoDB DynamoDBClient, tableName string, opts ...ClientOption) (*Client, error) {
	c := &Client{
		dynamoDB:         dynamoDB,
		tableName:        tableName,
		partitionKeyName: defaultPartitionKeyName,
		leaseDuration:    defaultLeaseDuration,
		heartbeatPeriod:  defaultHeartbeatPeriod,
		maxPause:         -1,
		clockPPM:         defaultClockPPM,
		rpcTimeout:       -1,
		retryBackoff:     defaultRetryWait,
		budget:           newRetryBudget(),
		owner:            ownerID(),
		clock:            defaultClock,
		newNonce:         random63,
		logger: &contextLoggerAdapter{
			logger: log.New(io.Discard, "", 0),
		},
	}
	for _, opt := range opts {
		opt(c)
	}
	if c.ownerName == "" {
		c.ownerName = strconv.FormatUint(c.owner, 10)
	}
	if err := c.configure(); err != nil {
		return nil, err
	}
	return c, nil
}

// defaultBound is the default pause bound and RPC timeout: 2 s, or a tenth
// of the lease if that is shorter, so that short leases (a few seconds) have
// a hold window without further options.
func defaultBound(lease time.Duration) time.Duration {
	return max(min(defaultMaxPause, lease/10), time.Millisecond)
}

func (c *Client) configure() error {
	if c.maxPause < 0 {
		c.maxPause = defaultBound(c.leaseDuration)
	}
	if c.rpcTimeout < 0 {
		c.rpcTimeout = defaultBound(c.leaseDuration)
	}
	switch {
	case c.leaseDuration <= 0 || c.leaseDuration > maxLease:
		return fmt.Errorf("%w: lease duration must be between 1ms and %s", ErrInvalidConfig, maxLease)
	case c.maxPause < 0 || c.maxPause > c.leaseDuration:
		return fmt.Errorf("%w: max pause must be between 0 and the lease duration", ErrInvalidConfig)
	case c.clockPPM >= 1000000:
		return fmt.Errorf("%w: clock rate error must be below 1,000,000 ppm", ErrInvalidConfig)
	case c.rpcTimeout < time.Millisecond || c.rpcTimeout > maxLease:
		return fmt.Errorf("%w: rpc timeout must be between 1ms and %s", ErrInvalidConfig, maxLease)
	case c.retryBackoff < time.Millisecond:
		return fmt.Errorf("%w: retry backoff must be at least 1ms", ErrInvalidConfig)
	case c.heartbeatPeriod < 0 || c.heartbeatPeriod > maxLease:
		return fmt.Errorf("%w: heartbeat period must be between 0 and %s", ErrInvalidConfig, maxLease)
	}
	c.leaseMs = millis(c.leaseDuration)
	hold, ok := core.HoldWindow(c.leaseMs, ceilMillis(c.maxPause), c.clockPPM)
	if !ok {
		return fmt.Errorf("%w: no hold window: the lease is too short for the clock rate error and pause bound",
			ErrInvalidConfig)
	}
	if !core.HeartbeatFits(ceilMillis(c.heartbeatPeriod), ceilMillis(c.rpcTimeout), c.clockPPM, hold) {
		return fmt.Errorf("%w: heartbeat period must be no more than half the length of the lease duration, "+
			"or locks might expire due to the heartbeat thread taking too long to update them: "+
			"(max(heartbeat, rpc timeout) + rpc timeout) / (1 - clock rate error) must be below the hold window %dms",
			ErrInvalidConfig, hold)
	}
	poll := ceilMillis(c.heartbeatPeriod)
	if poll == 0 {
		poll = ceilMillis(defaultHeartbeatPeriod)
	}
	c.cfg = core.Config{Lease: c.leaseMs, Hold: hold, Poll: poll}
	return nil
}

// HoldWindow is how long after sending the write that started or renewed
// its lease a holder treats the lease as valid: the lease less the
// allowances for clock rate error and pauses (docs/spec.md 3.2).
func (c *Client) HoldWindow() time.Duration {
	return time.Duration(c.cfg.Hold) * time.Millisecond
}

func (c *Client) nowMs() uint64 { return millis(c.clock()) }

// ClientOption reconfigure the lock client creation.
type ClientOption func(*Client)

// WithPartitionKeyName defines the key name used for asserting keys uniqueness.
func WithPartitionKeyName(s string) ClientOption {
	return func(c *Client) { c.partitionKeyName = s }
}

// WithSortKey defines the sort key name and value to use for asserting keys uniqueness. If not set,
// the sort key will not be used in DynamoDB calls.
func WithSortKey(name string, value string) ClientOption {
	return func(c *Client) {
		c.sortKeyName = name
		c.sortKeyValue = value
	}
}

// WithOwnerName sets the name stored with the locks this client holds. It is
// informational: the protocol identifies a client by a random 63-bit owner
// id, so two clients with the same name never mistake each other's locks.
func WithOwnerName(s string) ClientOption {
	return func(c *Client) { c.ownerName = s }
}

// WithLeaseDuration defines how long should the lease be held: a waiter takes
// over a lock whose item has not changed for this long. At most one hour, in
// whole milliseconds. Every client of a lock must use the same lease.
func WithLeaseDuration(d time.Duration) ClientOption {
	return func(c *Client) { c.leaseDuration = d }
}

// WithHeartbeatPeriod defines the frequency of the heartbeats. Set to zero to
// disable it; SendHeartbeat then renews a lock. It is also how often a waiter
// re-reads the item, unless WithRefreshPeriod says otherwise.
func WithHeartbeatPeriod(d time.Duration) ClientOption {
	return func(c *Client) { c.heartbeatPeriod = d }
}

// DisableHeartbeat disables automatic hearbeats. Use SendHeartbeat to freshen
// up the lock.
func DisableHeartbeat() ClientOption {
	return WithHeartbeatPeriod(0)
}

// WithMaxClockRateError bounds how far any client's clock may run from real
// time, in parts per million (docs/spec.md A1). Default 1,000.
func WithMaxClockRateError(ppm uint64) ClientOption {
	return func(c *Client) { c.clockPPM = ppm }
}

// WithMaxPause bounds the time from a check that Lock.IsExpired is false to
// the effect of the action it guards (docs/spec.md A3). Default 2 s, or a
// tenth of the lease if that is shorter.
func WithMaxPause(d time.Duration) ClientOption {
	return func(c *Client) { c.maxPause = d }
}

// WithRPCTimeout is the timeout of one DynamoDB request. A write that times
// out may still be applied later. Default 2 s, or a tenth of the lease if that
// is shorter.
func WithRPCTimeout(d time.Duration) ClientOption {
	return func(c *Client) { c.rpcTimeout = d }
}

// WithRetryBackoff is the first wait before retrying a request that got no
// answer; later ones double per consecutive failure, up to the poll period,
// and retries are budgeted by a token bucket (retry.go). Default 100 ms.
func WithRetryBackoff(d time.Duration) ClientOption {
	return func(c *Client) { c.retryBackoff = d }
}

// WithLogger injects a logger into the client, so its internals can be
// recorded.
func WithLogger(l Logger) ClientOption {
	return func(c *Client) { c.logger = &contextLoggerAdapter{l} }
}

// WithContextLogger injects a logger into the client, so its internals can be
// recorded.
func WithContextLogger(l ContextLogger) ClientOption {
	return func(c *Client) { c.logger = l }
}

// withClock replaces the clock and the random sources: a test hook for
// simulations under a fake clock.
func withClock(clk func() time.Duration, owner uint64, nonce func() uint64) ClientOption {
	return func(c *Client) {
		c.clock = clk
		if owner != 0 {
			c.owner = owner
		}
		if nonce != nil {
			c.newNonce = nonce
		}
	}
}

// withStepTrace installs a hook that sees every core step.
func withStepTrace(f func(me uint64, s core.State, ev core.Event, now, nonce uint64, r core.Result)) ClientOption {
	return func(c *Client) { c.stepTrace = f }
}

// AcquireLockOption allows to change how the lock is actually held by the
// client.
type AcquireLockOption func(*acquireLockOptions)

// WithData stores the content into the lock itself.
func WithData(b []byte) AcquireLockOption {
	return func(opt *acquireLockOptions) {
		opt.data = b
	}
}

// ReplaceData will force the new content to be stored in the key.
func ReplaceData() AcquireLockOption {
	return func(opt *acquireLockOptions) {
		opt.replaceData = true
	}
}

// FailIfLocked will not wait for a held lock, instead returning.
func FailIfLocked() AcquireLockOption {
	return func(opt *acquireLockOptions) {
		opt.failIfLocked = true
	}
}

// WithDeleteLockOnRelease is not supported: deleting the item restarts its
// version and breaks the fencing token (docs/spec.md 1.2). AcquireLock
// returns ErrDeleteUnsupported.
func WithDeleteLockOnRelease() AcquireLockOption {
	return func(opt *acquireLockOptions) {
		opt.deleteLockOnRelease = true
	}
}

// WithRefreshPeriod defines how often a waiter re-reads a held lock's item
// (if set to 10 seconds, for example, it would read it every 10 seconds).
// Default: the heartbeat period.
func WithRefreshPeriod(d time.Duration) AcquireLockOption {
	return func(opt *acquireLockOptions) {
		opt.refreshPeriod = d
	}
}

// WithAdditionalTimeToWaitForLock defines how long to wait in addition to the
// lease duration (if set to 10 minutes, this will try to acquire a lock for at
// least 10 minutes before giving up and returning an error). Default 1 s.
func WithAdditionalTimeToWaitForLock(d time.Duration) AcquireLockOption {
	return func(opt *acquireLockOptions) {
		opt.additionalTimeToWaitForLock = d
	}
}

// WithAdditionalAttributes stores some additional attributes with each lock.
// This can be used to add any arbitrary parameters to each lock row.
func WithAdditionalAttributes(attr map[string]types.AttributeValue) AcquireLockOption {
	return func(opt *acquireLockOptions) {
		opt.additionalAttributes = attr
	}
}

// WithSessionMonitor registers a callback that is triggered if the lock is
// about to expire: when at most safeTime of its hold window remains
// (Client.HoldWindow), because heartbeats have not renewed it.
//
// The callback runs at most once in a lock's lifetime, and not at all if the
// lock is already expired when the monitor checks it. The client keeps
// heartbeating the lock until it is released or lost. Lock.IsAlmostExpired
// reports the same condition. Consider an example which uses this mechanism
// for leader election: a callback that stops the instance from acting as the
// leader before its lease lapses.
func WithSessionMonitor(safeTime time.Duration, callback func()) AcquireLockOption {
	return func(opt *acquireLockOptions) {
		opt.sessionMonitor = &sessionMonitor{
			safeTime: safeTime,
			callback: callback,
		}
	}
}

// AcquireLock holds the defined lock. The given context is passed down to the
// underlying DynamoDB calls.
//
// It waits for a held lock up to its lease plus
// WithAdditionalTimeToWaitForLock, then returns a *LockNotGrantedError whose
// cause is a *TimeoutError. With FailIfLocked it returns a
// *LockNotGrantedError at once if the lock is held. A cancelled context ends
// the call with the context's error; a write in flight may still land, and
// the lock then expires after one lease.
func (c *Client) AcquireLock(ctx context.Context, key string, opts ...AcquireLockOption) (*Lock, error) {
	req := &acquireLockOptions{partitionKey: key}
	for _, opt := range opts {
		opt(req)
	}
	c.mu.RLock()
	defer c.mu.RUnlock()
	if c.closed {
		return nil, ErrClientClosed
	}
	if err := ctx.Err(); err != nil {
		return nil, err
	}
	if req.deleteLockOnRelease {
		return nil, ErrDeleteUnsupported
	}
	for k := range req.additionalAttributes {
		if c.isReservedAttr(k) {
			return nil, fmt.Errorf("additional attribute cannot be one of the following types: %s, %s, %s, %s, %s, %s, %s, %s, %s",
				c.partitionKeyName, attrOwnerID, attrOwnerName, attrFence, attrVersion, attrLeaseMs,
				attrReleased, attrWriter, attrData)
		}
	}
	l := &Lock{
		client:         c,
		key:            key,
		ownerName:      c.ownerName,
		sessionMonitor: req.sessionMonitor,
		reqs:           make(chan lockRequest),
		done:           make(chan struct{}),
		quit:           make(chan struct{}),
	}
	cfg := c.cfg
	if req.refreshPeriod > 0 {
		cfg.Poll = ceilMillis(req.refreshPeriod)
	}
	wait := defaultAdditionalWait
	if req.additionalTimeToWaitForLock > 0 {
		wait = req.additionalTimeToWaitForLock
	}
	start := c.nowMs()
	deadline := start + millis(wait)
	if !req.failIfLocked {
		deadline += c.leaseMs
	}
	ev := core.Event{Kind: core.EvAcquire, Deadline: deadline, NoWait: req.failIfLocked}
	var seen *item // the item last read, for its data and attributes
	for {
		cmd := l.stepWith(cfg, ev)
		switch cmd.Kind {
		case core.CmdRead:
			rr := c.read(ctx, key)
			switch {
			case rr.fatal:
				return nil, rr.err
			case rr.err != nil:
				if err := ctx.Err(); err != nil {
					return nil, err
				}
				// Back off, budgeted, but send the retry while it can still
				// be answered before the deadline.
				if err := c.sleepUntil(ctx, c.retryAt(c.nowMs(), deadline, c.retryBackoff)); err != nil {
					return nil, err
				}
				ev = rr.ev
			default:
				if rr.present {
					if rr.it.leaseMs > c.leaseMs {
						return nil, &LeaseMismatchError{RecordMs: rr.it.leaseMs, ConfiguredMs: c.leaseMs}
					}
					it := rr.it
					seen = &it
				}
				ev = rr.ev
			}
		case core.CmdCas:
			if l.hasPending() {
				// A write again after one whose outcome was unknown: a retry,
				// paced like one. The core dated it at its decision, which
				// is earlier than the send: conservative.
				if err := c.sleepUntil(ctx, c.retryAt(c.nowMs(), deadline, c.retryBackoff)); err != nil {
					return nil, err
				}
			}
			l.prepare(req, seen)
			cr := c.cas(ctx, key, cmd.HasExpect, cmd.Expect, l.itemFor(cmd.New, l.data))
			if cr.fatal {
				return nil, cr.err
			}
			if cr.ev.Kind == core.EvCasConflict && cr.ev.Present {
				it := cr.it
				seen = &it
			}
			ev = cr.ev
		case core.CmdSleepUntil:
			c.logger.Println(ctx, "Sleeping for a refresh period of ", time.Duration(cfg.Poll)*time.Millisecond)
			// A wake that is already due comes only at the deadline (the
			// core caps the wake there, and writes instead once the lease
			// has run out). Re-reading at once would spin, one read per
			// answer, until the millisecond clock moves on, so wait for
			// the next millisecond; then the core gives up. Found by
			// FuzzDriverNetwork (testdata/fuzz/FuzzDriverNetwork).
			until := cmd.Until
			if now := c.nowMs(); until <= now {
				until = now + 1
			}
			if err := c.sleepUntil(ctx, until); err != nil {
				return nil, err
			}
			ev = core.Event{Kind: core.EvWake}
		case core.CmdAcquired:
			c.locks.Store(l, struct{}{})
			if seen != nil && seen.rec.Owner == c.owner && seen.rec.Fence == cmd.Fence {
				// Our write was resolved by reading it back.
				l.data = seen.data
			}
			l.start()
			return l, nil
		case core.CmdNotAcquired:
			elapsed := time.Duration(c.nowMs()-start) * time.Millisecond
			if req.failIfLocked {
				return nil, &LockNotGrantedError{
					msg: "Didn't acquire lock because it is locked and request is configured not to retry.",
				}
			}
			return nil, &LockNotGrantedError{
				msg:   "Didn't acquire lock after sleeping",
				cause: &TimeoutError{Age: elapsed},
			}
		default:
			return nil, fmt.Errorf("dynamolock: internal error: unexpected command %d while acquiring", cmd.Kind)
		}
	}
}

// lastSend is the last local time (ms) at which a request can be sent and
// still be answered within its timeout by `bound`.
func lastSend(bound uint64, rpc time.Duration) uint64 {
	r := ceilMillis(rpc)
	if bound <= r {
		return 0
	}
	return bound - r
}

// sleepUntil waits until the local clock reads at least until (ms).
func (c *Client) sleepUntil(ctx context.Context, until uint64) error {
	for {
		now := c.nowMs()
		if now >= until {
			return nil
		}
		t := time.NewTimer(time.Duration(until-now) * time.Millisecond)
		select {
		case <-ctx.Done():
			t.Stop()
			return ctx.Err()
		case <-t.C:
		}
	}
}

// Get loads the given lock, but does not acquire the lock. It
// returns the metadata currently associated with the given lock. If the client
// pointer is the one who acquired the lock, it will return the lock, and
// operations such as releaseLock will work. However, if the client is not the
// one who acquired the lock, then operations like releaseLock will not work
// (after calling Get, the caller should check lockItem.isExpired()
// to figure out if it currently has the lock.) If the context is canceled, it
// is going to return the context error on local cache hit. The given context is
// passed down to the underlying dynamoDB call.
func (c *Client) Get(ctx context.Context, key string) (*Lock, error) {
	if c.isClosed() {
		return nil, ErrClientClosed
	}
	if err := ctx.Err(); err != nil {
		return nil, err
	}
	var mine *Lock
	c.locks.Range(func(l *Lock, _ struct{}) bool {
		if l.key == key && l.isHeld() {
			mine = l
			return false
		}
		return true
	})
	if mine != nil {
		return mine, nil
	}
	rr := c.read(ctx, key)
	if rr.err != nil {
		return nil, rr.err
	}
	if !rr.present {
		return &Lock{}, nil
	}
	return &Lock{
		client:    c,
		key:       key,
		readOnly:  true,
		data:      rr.it.data,
		ownerName: rr.it.ownerName,
		extra:     rr.it.extra,
	}, nil
}

func (c *Client) isClosed() bool {
	c.mu.RLock()
	closed := c.closed
	c.mu.RUnlock()
	return closed
}

// Close releases all of the locks. The given context is passed down
// to the underlying dynamoDB calls.
func (c *Client) Close(ctx context.Context) error {
	err := ErrClientClosed
	c.closeOnce.Do(func() {
		// Hold the write lock for the duration of the close operation
		// to prevent new locks from being acquired.
		c.mu.Lock()
		defer c.mu.Unlock()
		err = nil
		c.locks.Range(func(l *Lock, _ struct{}) bool {
			if _, rerr := l.release(ctx, nil); rerr != nil && err == nil {
				err = rerr
			}
			return true
		})
		c.closed = true
	})
	return err
}

// mergeAttributes is the attributes stored with a new acquisition: the
// existing item's, overridden by the caller's (as upstream).
func mergeAttributes(seen *item, attrs map[string]types.AttributeValue) map[string]types.AttributeValue {
	m := make(map[string]types.AttributeValue)
	if seen != nil {
		maps.Copy(m, seen.extra)
	}
	maps.Copy(m, attrs)
	return m
}

// DynamoDBClient defines the public interface that must be fulfilled for
// testing doubles.
type DynamoDBClient interface {
	GetItem(
		ctx context.Context,
		params *dynamodb.GetItemInput,
		optFns ...func(*dynamodb.Options),
	) (*dynamodb.GetItemOutput, error)
	PutItem(
		ctx context.Context,
		params *dynamodb.PutItemInput,
		optFns ...func(*dynamodb.Options),
	) (*dynamodb.PutItemOutput, error)
	UpdateItem(
		ctx context.Context,
		params *dynamodb.UpdateItemInput,
		optFns ...func(*dynamodb.Options),
	) (*dynamodb.UpdateItemOutput, error)
	DeleteItem(
		ctx context.Context,
		params *dynamodb.DeleteItemInput,
		optFns ...func(*dynamodb.Options),
	) (*dynamodb.DeleteItemOutput, error)
	CreateTable(
		ctx context.Context,
		params *dynamodb.CreateTableInput,
		optFns ...func(*dynamodb.Options),
	) (*dynamodb.CreateTableOutput, error)
}

var errInternal = errors.New("dynamolock: internal error")
