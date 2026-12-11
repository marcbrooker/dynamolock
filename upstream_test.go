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

// Reproductions of upstream dynamolock's problems (docs/spec.md section 7),
// running upstream's own code (internal/upstream, a copy of
// cirello.io/dynamolock/v5 at d230087) through its public API against the
// simulated store, with exact clocks (testing/synctest). Each test passes
// when it reproduces the problem, and fails if upstream's code no longer
// shows it. TestUpstreamScenariosOnFork runs the same scenarios on the fork.

import (
	"context"
	"errors"
	"sync"
	"testing"
	"testing/synctest"
	"time"

	"cirello.io/dynamolock/v5/internal/sim"
	"cirello.io/dynamolock/v5/internal/upstream"
	"github.com/aws/aws-sdk-go-v2/service/dynamodb"
	"github.com/aws/aws-sdk-go-v2/service/dynamodb/types"
)

// faultyConn wraps a simulated connection with scripted faults on its next
// UpdateItem (upstream's heartbeat): delay it in transit, or apply it and
// report a connection reset some time later.
type faultyConn struct {
	*sim.Conn
	mu         sync.Mutex
	delayNext  time.Duration
	resetAfter time.Duration // >0: apply the next update, then fail after this long
}

func (f *faultyConn) next() (delay, reset time.Duration) {
	f.mu.Lock()
	defer f.mu.Unlock()
	delay, reset = f.delayNext, f.resetAfter
	f.delayNext, f.resetAfter = 0, 0
	return delay, reset
}

func (f *faultyConn) UpdateItem(ctx context.Context, in *dynamodb.UpdateItemInput, o ...func(*dynamodb.Options)) (*dynamodb.UpdateItemOutput, error) {
	delay, reset := f.next()
	time.Sleep(delay)
	out, err := f.Conn.UpdateItem(ctx, in, o...)
	if reset > 0 {
		time.Sleep(reset)
		return nil, errors.New("read tcp: connection reset by peer")
	}
	return out, err
}

// PutItem gets the same scripted faults: the fork's heartbeats are PutItems.
func (f *faultyConn) PutItem(ctx context.Context, in *dynamodb.PutItemInput, o ...func(*dynamodb.Options)) (*dynamodb.PutItemOutput, error) {
	delay, reset := f.next()
	time.Sleep(delay)
	out, err := f.Conn.PutItem(ctx, in, o...)
	if reset > 0 {
		time.Sleep(reset)
		return nil, errors.New("read tcp: connection reset by peer")
	}
	return out, err
}

const upLease = 3 * time.Second

func upstreamPair(t *testing.T, store *sim.Store, nameA, nameB string) (a, b *upstream.Client, ca *faultyConn) {
	t.Helper()
	ca = &faultyConn{Conn: store.Connect()}
	var err error
	if a, err = upstream.New(ca, "locks", upstream.WithLeaseDuration(upLease), upstream.WithOwnerName(nameA),
		upstream.DisableHeartbeat()); err != nil {
		t.Fatal(err)
	}
	if b, err = upstream.New(store.Connect(), "locks", upstream.WithLeaseDuration(upLease), upstream.WithOwnerName(nameB),
		upstream.DisableHeartbeat()); err != nil {
		t.Fatal(err)
	}
	return a, b, ca
}

// acquireLater starts b's acquisition and reports when it succeeded.
func acquireLater(b *upstream.Client, key string) (done chan struct{}, at *time.Time) {
	done = make(chan struct{})
	at = new(time.Time)
	go func() {
		defer close(done)
		if _, err := b.AcquireLock(context.Background(), key, upstream.WithRefreshPeriod(10*time.Millisecond),
			upstream.WithAdditionalTimeToWaitForLock(10*time.Second)); err == nil {
			*at = time.Now()
		}
	}()
	return done, at
}

// U1: no margin. A heartbeats, then is cut off; with exact clocks it trusts
// its lease to the end, and B takes over one lease after it read A's last
// heartbeat. An action A checks shortly before its lease ends and that lands
// a few tens of milliseconds later (a GC pause, a slow syscall) lands after
// B's takeover.
func TestUpstreamU1NoMargin(t *testing.T) {
	synctest.Test(t, func(t *testing.T) {
		store := sim.NewStore(1, "locks", "key", sim.Faults{MaxLatency: 10 * time.Millisecond})
		a, b, ca := upstreamPair(t, store, "a", "b")
		la, err := a.AcquireLock(context.Background(), "k")
		if err != nil {
			t.Fatal(err)
		}
		done, bAt := acquireLater(b, "k")
		time.Sleep(time.Second)
		if err := a.SendHeartbeat(context.Background(), la); err != nil {
			t.Fatal(err)
		}
		ca.Kill()
		var lastValid time.Time
		for !la.IsExpired() {
			lastValid = time.Now()
			time.Sleep(time.Millisecond)
		}
		<-done
		const pause = 100 * time.Millisecond
		t.Logf("A's last valid check %s before B's takeover; an action %s after it lands %s after the takeover",
			bAt.Sub(lastValid), pause, lastValid.Add(pause).Sub(*bAt))
		if !lastValid.Add(pause).After(*bAt) {
			t.Fatal("U1 no longer reproduces: A's last valid check is more than a pause before B's takeover")
		}
		store.Drain()
	})
}

// U2: a heartbeat lands, but its answer is a connection reset a second
// later. The retry (HeartbeatRetries) reads the item, finds its own new
// RVN, writes it again unchanged and dates the lease from the retry. B,
// which saw the new RVN a second earlier, sees no change and takes over one
// lease after its own read: while A's IsExpired is still false.
func TestUpstreamU2RetryDatesLease(t *testing.T) {
	if !u2Scenario(t, true) {
		t.Fatal("U2 no longer reproduces: A's lease had expired when B took over")
	}
	t.Logf("with HeartbeatRetries, B took over while A's IsExpired was false")
	// Control: the same faults without retries keep A's old lease start.
	if u2Scenario(t, false) {
		t.Fatal("without retries, A's lease was still valid at B's takeover")
	}
}

// u2Scenario reports whether A's lease was still valid when B took over.
func u2Scenario(t *testing.T, retries bool) (overlap bool) {
	t.Helper()
	synctest.Test(t, func(t *testing.T) {
		store := sim.NewStore(1, "locks", "key", sim.Faults{MaxLatency: 10 * time.Millisecond})
		a, b, ca := upstreamPair(t, store, "a", "b")
		la, err := a.AcquireLock(context.Background(), "k")
		if err != nil {
			t.Fatal(err)
		}
		done, bAt := acquireLater(b, "k")
		time.Sleep(time.Second)
		ca.mu.Lock()
		ca.resetAfter = time.Second
		ca.mu.Unlock()
		var opts []upstream.SendHeartbeatOption
		if retries {
			opts = append(opts, upstream.HeartbeatRetries(3, 100*time.Millisecond))
		}
		_ = a.SendHeartbeat(context.Background(), la, opts...)
		ca.Kill()
		<-done
		if bAt.IsZero() {
			t.Fatal("B did not acquire")
		}
		overlap = !la.IsExpired()
		store.Drain()
	})
	return overlap
}

// Upstream issue #280: a heartbeat lands but its answer is lost (a reset);
// without retries the client keeps the old RVN, so its next heartbeat fails
// its condition and the client gives up a lock the item still names it as
// holding (spec P5). Nobody can take the lock for a whole lease.
func TestUpstreamIssue280SpuriousLoss(t *testing.T) {
	synctest.Test(t, func(t *testing.T) {
		store := sim.NewStore(1, "locks", "key", sim.Faults{MaxLatency: 10 * time.Millisecond})
		a, _, ca := upstreamPair(t, store, "a", "b")
		la, err := a.AcquireLock(context.Background(), "k")
		if err != nil {
			t.Fatal(err)
		}
		ca.mu.Lock()
		ca.resetAfter = time.Millisecond
		ca.mu.Unlock()
		if err := a.SendHeartbeat(context.Background(), la); err == nil {
			t.Fatal("the reset was not reported")
		}
		err = a.SendHeartbeat(context.Background(), la)
		var lng *upstream.LockNotGrantedError
		owner := store.Item("k")["ownerName"].(*types.AttributeValueMemberS).Value
		if !errors.As(err, &lng) || owner != "a" {
			t.Fatalf("#280 no longer reproduces: %v, owner %q", err, owner)
		}
		t.Logf("A was told %q while the item names %q", err, owner)
		store.Drain()
	})
}

// U4: UnsafeMatchOwnerOnly, with two clients sharing an owner name. A's
// heartbeat, sent while its lease is valid, is delayed in transit; B takes
// over meanwhile; A's heartbeat lands on B's item, matches by owner alone,
// and renews A's lease: both hold valid leases.
func TestUpstreamU4MatchOwnerOnly(t *testing.T) {
	if !u4Scenario(t, true) {
		t.Fatal("U4 no longer reproduces: A and B were not both valid")
	}
	t.Logf("after B's takeover, A's delayed owner-only heartbeat renewed A's lease: both valid")
	// Control: the same delay with the normal heartbeat condition fails.
	if u4Scenario(t, false) {
		t.Fatal("without UnsafeMatchOwnerOnly, A and B were both valid")
	}
}

// u4Scenario reports whether A and B both held valid leases after B's
// takeover.
func u4Scenario(t *testing.T, ownerOnly bool) (both bool) {
	t.Helper()
	synctest.Test(t, func(t *testing.T) {
		store := sim.NewStore(1, "locks", "key", sim.Faults{MaxLatency: 10 * time.Millisecond})
		a, b, ca := upstreamPair(t, store, "shared", "shared")
		la, err := a.AcquireLock(context.Background(), "k")
		if err != nil {
			t.Fatal(err)
		}
		done, bAt := acquireLater(b, "k")
		time.Sleep(upLease - 200*time.Millisecond)
		ca.mu.Lock()
		ca.delayNext = time.Second
		ca.mu.Unlock()
		var opts []upstream.SendHeartbeatOption
		if ownerOnly {
			opts = append(opts, upstream.UnsafeMatchOwnerOnly())
		}
		_ = a.SendHeartbeat(context.Background(), la, opts...)
		<-done
		if bAt.IsZero() {
			t.Fatal("B did not acquire")
		}
		both = !la.IsExpired()
		store.Drain()
	})
	return both
}

// U8: releasing a stale Lock for a key stops the heartbeats of the client's
// current session on that key, which then lapses with nobody releasing it.
func TestUpstreamU8StaleReleaseStopsHeartbeats(t *testing.T) {
	synctest.Test(t, func(t *testing.T) {
		store := sim.NewStore(1, "locks", "key", sim.Faults{})
		c, err := upstream.New(store.Connect(), "locks",
			upstream.WithLeaseDuration(upLease), upstream.WithHeartbeatPeriod(time.Second))
		if err != nil {
			t.Fatal(err)
		}
		ctx := context.Background()
		l1, err := c.AcquireLock(ctx, "k")
		if err != nil {
			t.Fatal(err)
		}
		if _, err := c.ReleaseLock(ctx, l1); err != nil {
			t.Fatal(err)
		}
		l2, err := c.AcquireLock(ctx, "k")
		if err != nil {
			t.Fatal(err)
		}
		_, _ = c.ReleaseLock(ctx, l1) // stale: l1 was already released
		rvn := func() string { return store.Item("k")["recordVersionNumber"].(*types.AttributeValueMemberS).Value }
		before := rvn()
		time.Sleep(5 * time.Second)
		if rvn() != before || !l2.IsExpired() {
			t.Fatal("U8 no longer reproduces: the current session's heartbeats continued")
		}
		t.Logf("l2 was never released, yet its heartbeats stopped and it expired")
		_ = c.Close(ctx)
		store.Drain()
	})
}

// U9: IsExpired blocks while a heartbeat is in flight: upstream holds the
// Lock's semaphore across the heartbeat's request, so the check a holder
// makes before acting waits for DynamoDB (up to the heartbeat's timeout).
func TestUpstreamU9IsExpiredBlocksOnHeartbeat(t *testing.T) {
	synctest.Test(t, func(t *testing.T) {
		store := sim.NewStore(1, "locks", "key", sim.Faults{})
		a, _, ca := upstreamPair(t, store, "a", "b")
		la, err := a.AcquireLock(context.Background(), "k")
		if err != nil {
			t.Fatal(err)
		}
		ca.mu.Lock()
		ca.delayNext = 500 * time.Millisecond
		ca.mu.Unlock()
		hb := make(chan struct{})
		go func() {
			_ = a.SendHeartbeat(context.Background(), la)
			close(hb)
		}()
		time.Sleep(100 * time.Millisecond)
		if _, ok := la.TryIsExpired(); ok {
			t.Fatal("U9 no longer reproduces: IsExpired would not block")
		}
		<-hb
		t.Logf("IsExpired would have blocked behind the in-flight heartbeat")
		store.Drain()
	})
}

// The scenarios above, on the fork's client: none of them reproduces.
func TestUpstreamScenariosOnFork(t *testing.T) {
	pair := func(t *testing.T, store *sim.Store) (a, b *Client, ca *faultyConn) {
		ca = &faultyConn{Conn: store.Connect()}
		origin := time.Now()
		clk := func() time.Duration { return time.Since(origin) }
		opts := []ClientOption{WithLeaseDuration(upLease), DisableHeartbeat(), WithMaxPause(100 * time.Millisecond),
			withClock(clk, 0, nil)}
		var err error
		if a, err = New(ca, "locks", opts...); err != nil {
			t.Fatal(err)
		}
		if b, err = New(store.Connect(), "locks", opts...); err != nil {
			t.Fatal(err)
		}
		return a, b, ca
	}
	later := func(b *Client) (chan struct{}, *time.Time) {
		done, at := make(chan struct{}), new(time.Time)
		go func() {
			defer close(done)
			if _, err := b.AcquireLock(context.Background(), "k", WithRefreshPeriod(10*time.Millisecond),
				WithAdditionalTimeToWaitForLock(10*time.Second)); err == nil {
				*at = time.Now()
			}
		}()
		return done, at
	}
	t.Run("U1", func(t *testing.T) {
		synctest.Test(t, func(t *testing.T) {
			store := sim.NewStore(1, "locks", "key", sim.Faults{MaxLatency: 10 * time.Millisecond})
			a, b, ca := pair(t, store)
			la, err := a.AcquireLock(context.Background(), "k")
			if err != nil {
				t.Fatal(err)
			}
			done, bAt := later(b)
			time.Sleep(time.Second)
			if err := a.SendHeartbeat(context.Background(), la); err != nil {
				t.Fatal(err)
			}
			ca.Kill()
			var lastValid time.Time
			for !la.IsExpired() {
				lastValid = time.Now()
				time.Sleep(time.Millisecond)
			}
			<-done
			if lastValid.Add(100 * time.Millisecond).After(*bAt) {
				t.Fatalf("an action 100ms after A's last valid check lands %s after B's takeover",
					lastValid.Add(100*time.Millisecond).Sub(*bAt))
			}
			_ = a.Close(context.Background())
			_ = b.Close(context.Background())
			store.Drain()
		})
	})
	t.Run("U2", func(t *testing.T) {
		synctest.Test(t, func(t *testing.T) {
			store := sim.NewStore(1, "locks", "key", sim.Faults{MaxLatency: 10 * time.Millisecond})
			a, b, ca := pair(t, store)
			la, err := a.AcquireLock(context.Background(), "k")
			if err != nil {
				t.Fatal(err)
			}
			done, bAt := later(b)
			time.Sleep(time.Second)
			ca.mu.Lock()
			ca.resetAfter = time.Second
			ca.mu.Unlock()
			_ = a.SendHeartbeat(context.Background(), la, HeartbeatRetries(3, 100*time.Millisecond))
			ca.Kill()
			<-done
			if bAt.IsZero() || !la.IsExpired() {
				t.Fatalf("B acquired %v; A expired %v", !bAt.IsZero(), la.IsExpired())
			}
			_ = a.Close(context.Background())
			_ = b.Close(context.Background())
			store.Drain()
		})
	})
	t.Run("issue280", func(t *testing.T) {
		synctest.Test(t, func(t *testing.T) {
			store := sim.NewStore(1, "locks", "key", sim.Faults{MaxLatency: 10 * time.Millisecond})
			a, _, ca := pair(t, store)
			la, err := a.AcquireLock(context.Background(), "k")
			if err != nil {
				t.Fatal(err)
			}
			ca.mu.Lock()
			ca.resetAfter = time.Millisecond
			ca.mu.Unlock()
			if err := a.SendHeartbeat(context.Background(), la); err != nil {
				t.Fatalf("a heartbeat that landed was reported as %v", err)
			}
			if err := a.SendHeartbeat(context.Background(), la); err != nil || la.IsExpired() {
				t.Fatalf("next heartbeat: %v, expired %v", err, la.IsExpired())
			}
			_ = a.Close(context.Background())
			store.Drain()
		})
	})
}

// issue446Upstream runs upstream's session monitor for a holder cut off from
// the store right after it acquired (the issue's setting, in real time and
// scaled down: a 2 s lease, 500 ms heartbeats). It reports when the callback
// ran (zero if never), how often, and when IsExpired turned true. It does
// not run under synctest: upstream's monitor waits on the Lock's semaphore
// (a plain mutex, held across the heartbeat's request), which a bubble
// treats as never idle.
func issue446Upstream(t *testing.T, safe time.Duration) (acquired, fired, expired time.Time, calls int) {
	t.Helper()
	store := sim.NewStore(1, "locks", "key", sim.Faults{})
	conn := store.Connect()
	c, err := upstream.New(conn, "locks", upstream.WithLeaseDuration(2*time.Second),
		upstream.WithHeartbeatPeriod(500*time.Millisecond), upstream.WithOwnerName("a"))
	if err != nil {
		t.Fatal(err)
	}
	var mu sync.Mutex
	l, err := c.AcquireLock(context.Background(), "k", upstream.WithSessionMonitor(safe, func() {
		mu.Lock()
		defer mu.Unlock()
		calls++
		fired = time.Now()
	}))
	if err != nil {
		t.Fatal(err)
	}
	acquired = time.Now()
	conn.Cut(time.Hour)
	for {
		if e, ok := l.TryIsExpired(); ok && e {
			expired = time.Now()
			break
		}
		time.Sleep(5 * time.Millisecond)
	}
	time.Sleep(time.Second)
	mu.Lock()
	defer mu.Unlock()
	return acquired, fired, expired, calls
}

// Upstream issue #446 (closed as a question): with the issue's setting, a
// safe time equal to the lease, upstream's callback never runs when the
// holder is cut off from the store. Upstream's monitor fires safeTime after
// the last successful heartbeat, which is no earlier than the lease's end,
// and then sees the lease expired and returns. With a smaller safe time the
// callback can also be late or missing: the monitor waits on the Lock's
// semaphore, which the in-flight heartbeat holds (U9), so it can lose the
// race to the next heartbeat until the lease has expired (seen with a safe
// time of half the lease: one run fired 0.5 s late, one never fired). That
// case is racy and not asserted. Runs in real time (about 3 s), see
// issue446Upstream.
func TestUpstreamIssue446NeverFires(t *testing.T) {
	if testing.Short() {
		t.Skip("real-time test")
	}
	_, fired, expired, calls := issue446Upstream(t, 2*time.Second)
	if calls != 0 {
		t.Fatalf("#446 no longer reproduces: callback ran %d times, at %v (expired %v)", calls, fired, expired)
	}
	t.Logf("safe time = lease: the callback never ran; IsExpired turned true")
}
