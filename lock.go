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
	"sync"
	"time"

	"cirello.io/dynamolock/v5/internal/core"
	"github.com/aws/aws-sdk-go-v2/service/dynamodb/types"
)

// Lock is one lock session: the client's hold on one key, from acquisition
// to release or loss. A Lock returned by Client.Get for a key this client
// does not hold is a read-only copy of the item.
type Lock struct {
	client   *Client
	key      string
	readOnly bool

	mu    sync.Mutex
	st    core.State // the core's state; guarded by mu
	ended error      // why the session ended, once it has; guarded by mu

	// Carried in the item; guarded by mu once the session runs.
	data      []byte
	ownerName string
	extra     map[string]types.AttributeValue

	sessionMonitor *sessionMonitor

	reqs     chan lockRequest
	done     chan struct{} // closed when the session's goroutine exits
	quit     chan struct{} // closed when the session ends
	quitOnce sync.Once
}

type lockRequest struct {
	heartbeat *sendHeartbeatOptions // a heartbeat, or else a release
	release   *releaseLockOptions
	reply     chan lockReply
}

type lockReply struct {
	applied bool
	err     error
}

// stepWith runs one core step under cfg at the current time with a fresh
// nonce, and returns the command.
func (l *Lock) stepWith(cfg core.Config, ev core.Event) core.Command {
	c := l.client
	now := c.nowMs()
	nonce := c.newNonce()
	l.mu.Lock()
	r := core.Step(cfg, c.owner, l.st, ev, now, nonce)
	if c.stepTrace != nil {
		c.stepTrace(c.owner, l.st, ev, now, nonce, r)
	}
	l.st = r.S
	l.mu.Unlock()
	return r.C
}

func (l *Lock) step(ev core.Event) core.Command { return l.stepWith(l.client.cfg, ev) }

// prepare fixes the data and attributes of an acquiring write: the caller's
// data with ReplaceData, else the existing item's, else the caller's (as
// upstream).
func (l *Lock) prepare(req *acquireLockOptions, seen *item) {
	l.extra = mergeAttributes(seen, req.additionalAttributes)
	switch {
	case req.replaceData:
		l.data = req.data
	case seen != nil && seen.data != nil:
		l.data = seen.data
	default:
		l.data = req.data
	}
}

func (l *Lock) itemFor(rec core.Record, data []byte) item {
	return item{rec: rec, leaseMs: l.client.leaseMs, ownerName: l.ownerName, data: data, extra: l.extra}
}

// start runs the session's goroutine, which heartbeats and serves
// SendHeartbeat and release requests, and the session monitor.
func (l *Lock) start() {
	go l.run()
	if l.sessionMonitor != nil && l.sessionMonitor.callback != nil {
		go l.monitor()
	}
}

func (l *Lock) run() {
	defer close(l.done)
	defer l.client.locks.Delete(l)
	ctx := context.Background()
	var tick <-chan time.Time
	if l.client.heartbeatPeriod > 0 {
		t := time.NewTicker(l.client.heartbeatPeriod)
		defer t.Stop()
		tick = t.C
	}
	for !l.isEnded() {
		select {
		case <-tick:
			if err := l.renew(ctx, &sendHeartbeatOptions{}); err != nil {
				l.client.logger.Println(ctx, "error sending heartbeat to", l.key, ":", err)
			}
		case <-l.quit:
			return
		case r := <-l.reqs:
			var rep lockReply
			if r.heartbeat != nil {
				rep.err = l.renew(ctx, r.heartbeat)
			} else {
				rep.applied, rep.err = l.releaseNow(ctx, r.release)
			}
			r.reply <- rep
		}
	}
}

// hasPending reports whether an acquisition is tracking an earlier write
// whose outcome was unknown.
func (l *Lock) hasPending() bool {
	l.mu.Lock()
	defer l.mu.Unlock()
	return l.st.HasPending
}

func (l *Lock) isEnded() bool {
	l.mu.Lock()
	defer l.mu.Unlock()
	return l.ended != nil
}

// isHeld is true while the session holds the lock (whatever its lease's
// validity).
func (l *Lock) isHeld() bool {
	if l == nil || l.client == nil || l.readOnly {
		return false
	}
	l.mu.Lock()
	defer l.mu.Unlock()
	return l.ended == nil && core.IsHolder(l.st)
}

func (l *Lock) end(err error) {
	l.mu.Lock()
	if l.ended == nil {
		l.ended = err
	}
	l.mu.Unlock()
	l.client.locks.Delete(l)
	l.quitOnce.Do(func() { close(l.quit) })
}

// request hands r to the session goroutine and waits for its reply.
func (l *Lock) request(ctx context.Context, r lockRequest) lockReply {
	r.reply = make(chan lockReply, 1)
	select {
	case l.reqs <- r:
	case <-l.done:
		return lockReply{err: ErrLockAlreadyReleased}
	case <-ctx.Done():
		return lockReply{err: ctx.Err()}
	}
	// Once accepted, the request runs to completion in the session; a caller
	// that stops waiting gets its context's error.
	select {
	case rep := <-r.reply:
		return rep
	case <-ctx.Done():
		return lockReply{err: ctx.Err()}
	}
}

func (l *Lock) renew(ctx context.Context, opts *sendHeartbeatOptions) error {
	l.mu.Lock()
	data := l.data
	l.mu.Unlock()
	if opts.deleteData {
		data = nil
	} else if len(opts.data) > 0 {
		data = opts.data
	}
	_, err := l.drive(ctx, l.step(core.Event{Kind: core.EvRenew}), data, opts.retriesWait)
	return err
}

// releaseNow releases from the session goroutine (docs/spec.md 3.3).
func (l *Lock) releaseNow(ctx context.Context, opts *releaseLockOptions) (bool, error) {
	l.mu.Lock()
	data := l.data
	l.mu.Unlock()
	if opts != nil && len(opts.data) > 0 {
		data = opts.data
	}
	return l.drive(ctx, l.step(core.Event{Kind: core.EvRelease}), data, 0)
}

// drive executes the core's commands for a holder until it has none, and
// reports whether a release was applied.
func (l *Lock) drive(ctx context.Context, cmd core.Command, data []byte, retryWait time.Duration) (bool, error) {
	c := l.client
	for {
		switch cmd.Kind {
		case core.CmdNothing:
			return false, nil
		case core.CmdCas:
			cr := c.cas(ctx, l.key, cmd.HasExpect, cmd.Expect, l.itemFor(cmd.New, data))
			if cr.fatal {
				// Not applied, and retrying will not help: stop acting on
				// the lock, which expires on its own.
				err := fmt.Errorf("dynamolock: lock %q: %w", l.key, cr.err)
				l.end(err)
				return false, err
			}
			if cr.kind == core.EvCasOk {
				l.mu.Lock()
				l.data = data
				l.mu.Unlock()
			}
			cmd = l.step(core.Event{Kind: cr.kind, Present: cr.present, Rec: cr.it.rec})
		case core.CmdRead:
			rr := c.read(ctx, l.key)
			if rr.fatal {
				err := fmt.Errorf("dynamolock: lock %q: %w", l.key, rr.err)
				l.end(err)
				return false, err
			}
			if rr.err != nil {
				// Back off, budgeted, but read again while an answer can
				// still arrive before the lease runs out.
				l.mu.Lock()
				end := l.st.LeaseStart + c.cfg.Hold
				l.mu.Unlock()
				base := c.retryBackoff
				if retryWait > 0 {
					base = retryWait
				}
				_ = c.sleepUntil(ctx, c.retryAt(c.nowMs(), end, base))
				cmd = l.step(core.Event{Kind: core.EvReadFailed})
				continue
			}
			if rr.present && rr.it.rec.Owner == c.owner {
				l.mu.Lock()
				l.data = rr.it.data
				l.mu.Unlock()
			}
			cmd = l.step(core.Event{Kind: core.EvReadDone, Present: rr.present, Rec: rr.it.rec})
		case core.CmdLost:
			err := &LockNotGrantedError{msg: "already acquired lock, stopping heartbeats"}
			l.end(err)
			return false, err
		case core.CmdExpired:
			err := &LockNotGrantedError{msg: "lease expired while a heartbeat was unresolved"}
			l.end(err)
			return false, err
		case core.CmdReleased:
			l.end(ErrLockAlreadyReleased)
			return cmd.Applied, nil
		case core.CmdNotReleased:
			l.end(ErrLockAlreadyReleased)
			return false, ErrNotReleased
		default:
			err := fmt.Errorf("%w: unexpected command %d while holding", errInternal, cmd.Kind)
			l.end(err)
			return false, err
		}
	}
}

// release ends the session (docs/spec.md 3.3).
func (l *Lock) release(ctx context.Context, opts *releaseLockOptions) (bool, error) {
	rep := l.request(ctx, lockRequest{release: opts})
	if errors.Is(rep.err, ErrLockAlreadyReleased) {
		return false, nil
	}
	return rep.applied, rep.err
}

// Data returns the content of the lock, if any is available.
func (l *Lock) Data() []byte {
	if l == nil {
		return nil
	}
	l.mu.Lock()
	defer l.mu.Unlock()
	return l.data
}

// Close releases the lock using the given context.
func (l *Lock) Close(ctx context.Context) error {
	if l != nil && l.client != nil {
		if l.IsExpired() {
			return ErrLockAlreadyReleased
		}
		_, err := l.client.ReleaseLock(ctx, l)
		return err
	}
	return ErrCannotReleaseNullLock
}

// IsExpired reports whether this client may no longer act on the lock: it
// is true unless the session holds the lock and its hold window
// (Client.HoldWindow) has not run out (docs/spec.md P1, 3.2). Check it
// immediately before each action it guards, and act within the client's
// max pause (WithMaxPause). For data in DynamoDB, a fenced write
// (Client.FencedWrite) gives exclusion that does not depend on clocks.
func (l *Lock) IsExpired() bool {
	if l == nil || l.client == nil || l.readOnly {
		return true
	}
	now := l.client.nowMs()
	l.mu.Lock()
	defer l.mu.Unlock()
	return l.ended != nil || !core.IsValid(l.client.cfg, l.st, now)
}

// remainingHold is how much of the hold window is left, and whether the
// lease is still valid.
func (l *Lock) remainingHold() (time.Duration, bool) {
	now := l.client.nowMs()
	l.mu.Lock()
	defer l.mu.Unlock()
	if l.ended != nil || !core.IsValid(l.client.cfg, l.st, now) {
		return 0, false
	}
	left := l.client.cfg.Hold - (now - l.st.LeaseStart)
	return time.Duration(left) * time.Millisecond, true
}

// Fence returns the session's fencing token: larger than every earlier
// session's for this key (docs/spec.md P2). Resources outside DynamoDB can
// reject requests carrying a fence lower than the largest they have seen.
// It is 0 for a Lock that is not held.
func (l *Lock) Fence() uint64 {
	if l == nil || l.client == nil || l.readOnly {
		return 0
	}
	l.mu.Lock()
	defer l.mu.Unlock()
	f, _ := core.Fence(l.st)
	return f
}

// OwnerName returns the lock's owner.
func (l *Lock) OwnerName() string {
	if l == nil {
		return ""
	}
	return l.ownerName
}

// AdditionalAttributes returns the lock's additional data stored during
// acquisition.
func (l *Lock) AdditionalAttributes() map[string]types.AttributeValue {
	addAttr := make(map[string]types.AttributeValue)
	if l != nil {
		l.mu.Lock()
		maps.Copy(addAttr, l.extra)
		l.mu.Unlock()
	}
	return addAttr
}

// IsAlmostExpired returns whether or not the lock is entering the "danger
// zone" time period: at most the session monitor's safe time remains of its
// hold window.
//
// It returns ErrLockAlreadyReleased if the lock has been released or has
// expired, and ErrSessionMonitorNotSet if it was acquired without
// WithSessionMonitor.
func (l *Lock) IsAlmostExpired() (bool, error) {
	if l == nil {
		return false, ErrLockAlreadyReleased
	}
	if l.sessionMonitor == nil {
		return false, ErrSessionMonitorNotSet
	}
	left, ok := l.remainingHold()
	if !ok {
		return false, ErrLockAlreadyReleased
	}
	return left <= l.sessionMonitor.safeTime, nil
}

// Errors related to session manager life-cycle.
var (
	ErrSessionMonitorNotSet  = errors.New("session monitor is not set")
	ErrLockAlreadyReleased   = errors.New("lock is already released")
	ErrCannotReleaseNullLock = errors.New("cannot release null lock item")
	ErrOwnerMismatched       = errors.New("lock owner mismatched")
)
