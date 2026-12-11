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

// Tests driven by upstream issues, on the fork's public API against the
// simulated store, under testing/synctest (docs/spec.md section 7):
//
//   - #446: the session monitor's callback never fired under a partition.
//   - #560, #15: heartbeat goroutines outlive the lock.

import (
	"context"
	"runtime"
	"sync"
	"testing"
	"testing/synctest"
	"time"

	"cirello.io/dynamolock/v5/internal/sim"
)

// issueClient is a client with exact clocks (origin taken inside the
// bubble), a 10 s lease and 3 s heartbeats.
func issueClient(t *testing.T, conn *sim.Conn, opts ...ClientOption) *Client {
	t.Helper()
	origin := time.Now()
	clk := func() time.Duration { return time.Since(origin) }
	opts = append([]ClientOption{
		WithLeaseDuration(10 * time.Second), WithHeartbeatPeriod(3 * time.Second),
		WithMaxPause(100 * time.Millisecond), withClock(clk, 0, nil),
	}, opts...)
	c, err := New(conn, "locks", opts...)
	if err != nil {
		t.Fatal(err)
	}
	return c
}

// monitorProbe records when a session monitor's callback ran.
type monitorProbe struct {
	mu    sync.Mutex
	fired []time.Time
}

func (p *monitorProbe) callback() {
	p.mu.Lock()
	p.fired = append(p.fired, time.Now())
	p.mu.Unlock()
}

func (p *monitorProbe) times() []time.Time {
	p.mu.Lock()
	defer p.mu.Unlock()
	return append([]time.Time(nil), p.fired...)
}

// waitExpired polls l.IsExpired and returns when it first became true.
func waitExpired(l *Lock) time.Time {
	for !l.IsExpired() {
		time.Sleep(time.Millisecond)
	}
	return time.Now()
}

// #446: a holder cut off from the store (a partition, or a killed path)
// gets its callback once, while its lease is still valid.
func TestIssue446SessionMonitorFiresUnderPartition(t *testing.T) {
	const safe = 4 * time.Second
	for name, cut := range map[string]func(*sim.Conn){
		"cut":  func(c *sim.Conn) { c.Cut(time.Hour) },
		"kill": func(c *sim.Conn) { c.Kill() },
	} {
		t.Run(name, func(t *testing.T) {
			synctest.Test(t, func(t *testing.T) {
				store := sim.NewStore(1, "locks", "key", sim.Faults{MaxLatency: 10 * time.Millisecond})
				conn := store.Connect()
				c := issueClient(t, conn)
				var p monitorProbe
				l, err := c.AcquireLock(context.Background(), "k", WithSessionMonitor(safe, p.callback))
				if err != nil {
					t.Fatal(err)
				}
				acquired := time.Now()
				cut(conn)
				expiredAt := waitExpired(l)
				time.Sleep(time.Minute) // far past the lease: no second call
				got := p.times()
				if len(got) != 1 {
					t.Fatalf("callback ran %d times, want once", len(got))
				}
				if got[0].After(expiredAt) {
					t.Fatalf("callback at +%s, after IsExpired turned true at +%s",
						got[0].Sub(acquired), expiredAt.Sub(acquired))
				}
				if want := c.HoldWindow() - safe; got[0].Sub(acquired) > want+100*time.Millisecond {
					t.Fatalf("callback at +%s, want about +%s", got[0].Sub(acquired), want)
				}
				_ = c.Close(context.Background())
				store.Drain()
			})
		})
	}
}

// The callback does not fire while heartbeats keep the lease fresh, nor
// after a normal release or a client Close, and a session whose lease has
// lapsed before the danger zone is reached (safe time 0) is not called late.
func TestIssue446SessionMonitorQuiet(t *testing.T) {
	synctest.Test(t, func(t *testing.T) {
		store := sim.NewStore(1, "locks", "key", sim.Faults{MaxLatency: 10 * time.Millisecond})
		c := issueClient(t, store.Connect())
		var healthy, released, closed monitorProbe
		ctx := context.Background()
		lh, err := c.AcquireLock(ctx, "healthy", WithSessionMonitor(4*time.Second, healthy.callback))
		if err != nil {
			t.Fatal(err)
		}
		lr, err := c.AcquireLock(ctx, "released", WithSessionMonitor(4*time.Second, released.callback))
		if err != nil {
			t.Fatal(err)
		}
		if _, err := c.AcquireLock(ctx, "closed", WithSessionMonitor(4*time.Second, closed.callback)); err != nil {
			t.Fatal(err)
		}
		time.Sleep(2 * time.Second)
		if ok, err := c.ReleaseLock(ctx, lr); !ok || err != nil {
			t.Fatalf("release: %v %v", ok, err)
		}
		time.Sleep(time.Minute) // heartbeats renew "healthy" the whole time
		if lh.IsExpired() {
			t.Fatal("healthy lock lost")
		}
		if err := c.Close(ctx); err != nil {
			t.Fatal(err)
		}
		time.Sleep(time.Minute)
		for name, p := range map[string]*monitorProbe{"healthy": &healthy, "released": &released, "closed": &closed} {
			if n := len(p.times()); n != 0 {
				t.Errorf("%s: callback ran %d times", name, n)
			}
		}
		store.Drain()
	})
	synctest.Test(t, func(t *testing.T) {
		store := sim.NewStore(1, "locks", "key", sim.Faults{})
		conn := store.Connect()
		c := issueClient(t, conn)
		var p monitorProbe
		l, err := c.AcquireLock(context.Background(), "k", WithSessionMonitor(0, p.callback))
		if err != nil {
			t.Fatal(err)
		}
		conn.Kill()
		expiredAt := waitExpired(l)
		time.Sleep(time.Minute)
		got := p.times()
		if len(got) > 1 || (len(got) == 1 && got[0].After(expiredAt)) {
			t.Fatalf("callback times %v, lease expired at %v", got, expiredAt)
		}
		_ = c.Close(context.Background())
		store.Drain()
	})
}

// settled lets every goroutine of the bubble block, then counts them.
func settled() int {
	synctest.Wait()
	return runtime.NumGoroutine()
}

// #560 and #15: the session's goroutine and its monitor's goroutine exit
// when the session ends, however it ends.
func TestIssueGoroutinesExitWhenSessionEnds(t *testing.T) {
	type env struct {
		store  *sim.Store
		conn   *sim.Conn
		c      *Client
		other  *Client
		active *Lock
	}
	cases := map[string]func(t *testing.T, e *env){
		"released": func(t *testing.T, e *env) {
			if ok, err := e.c.ReleaseLock(context.Background(), e.active); !ok || err != nil {
				t.Fatalf("release: %v %v", ok, err)
			}
		},
		"client closed": func(t *testing.T, e *env) {
			if err := e.c.Close(context.Background()); err != nil {
				t.Fatal(err)
			}
		},
		"expired: unresolved heartbeat past the lease": func(t *testing.T, e *env) {
			e.conn.Kill()
			waitExpired(e.active)
			time.Sleep(time.Minute)
		},
		"lost: another client took over": func(t *testing.T, e *env) {
			e.conn.Cut(15 * time.Second) // past the lease, then heals
			l, err := e.other.AcquireLock(context.Background(), "k")
			if err != nil {
				t.Fatal(err)
			}
			time.Sleep(time.Minute) // A's next heartbeat finds B's item
			if !e.active.IsExpired() {
				t.Fatal("A still holds after B's takeover")
			}
			_, _ = e.other.ReleaseLock(context.Background(), l)
		},
	}
	for name, end := range cases {
		t.Run(name, func(t *testing.T) {
			synctest.Test(t, func(t *testing.T) {
				store := sim.NewStore(1, "locks", "key", sim.Faults{MaxLatency: 10 * time.Millisecond})
				e := &env{store: store, conn: store.Connect()}
				e.c = issueClient(t, e.conn)
				e.other = issueClient(t, store.Connect())
				base := settled()
				var p monitorProbe
				var err error
				e.active, err = e.c.AcquireLock(context.Background(), "k", WithSessionMonitor(4*time.Second, p.callback))
				if err != nil {
					t.Fatal(err)
				}
				if n := settled(); n < base+2 {
					t.Fatalf("running session has %d goroutines, baseline %d: expected a session and a monitor", n, base)
				}
				end(t, e)
				store.Drain()
				if n := settled(); n > base {
					buf := make([]byte, 1<<16)
					buf = buf[:runtime.Stack(buf, true)]
					t.Fatalf("%d goroutines after the session ended, baseline %d\n%s", n, base, buf)
				}
				_ = e.c.Close(context.Background())
				_ = e.other.Close(context.Background())
			})
		})
	}
}
