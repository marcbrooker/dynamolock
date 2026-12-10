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
	"math/rand/v2"
	"sync"
	"time"
)

// A store that is failing is often overloaded, and retries add load at the
// worst moment. The client bounds what it adds with a retry token bucket
// ("adaptive retries", https://brooker.co.za/blog/2022/02/28/retries.html):
// every request DynamoDB answers deposits a tenth of a token, up to ten;
// every retry of a failed request spends one. With the bucket empty, a retry
// waits a whole poll period, as if the request had simply not been retried
// and the client were polling. Retries also back off exponentially from the
// base delay, doubling per consecutive failure of the client, up to the poll
// period, with jitter between half and all of the delay.
//
// This is timing only: the core decides what to send, the budget only
// when. Delaying a request is safe for every property, since the core
// dates a lease from the time it decided to send, which is earlier.
// The bucket counts tenths of a token, so ten deposits make exactly one.
const (
	retryBucketSize = 100 // ten tokens
	retryDeposit    = 1   // a tenth of a token
	retryCost       = 10  // one token
)

type retryBudget struct {
	mu       sync.Mutex
	tokens   int // tenths
	failures int
}

func newRetryBudget() *retryBudget { return &retryBudget{tokens: retryBucketSize} }

// answered records a request DynamoDB answered (any answer, a failed
// condition included).
func (b *retryBudget) answered() {
	b.mu.Lock()
	defer b.mu.Unlock()
	b.tokens = min(retryBucketSize, b.tokens+retryDeposit)
	b.failures = 0
}

// failed records a request that got no answer (a timeout, a dropped
// connection, throttling, a server error).
func (b *retryBudget) failed() {
	b.mu.Lock()
	defer b.mu.Unlock()
	b.failures++
}

// delay is how long to wait before retrying after a failure: the backoff,
// jittered, if a token is available (and spends it), else the whole poll
// period.
func (b *retryBudget) delay(base, poll time.Duration) time.Duration {
	b.mu.Lock()
	defer b.mu.Unlock()
	d := poll
	if b.tokens >= retryCost {
		b.tokens -= retryCost
		d = base
		for i := 1; i < b.failures && d < poll; i++ {
			d *= 2
		}
		d = min(d, poll)
	}
	if d <= 0 {
		return 0
	}
	return d/2 + time.Duration(rand.Int64N(int64(d/2)+1))
}

// retryAt is the local time (ms) at which to retry a failed request: after
// the budget's delay from base, but no later than the last moment at which
// a request can still be answered within its timeout before `bound`, the
// deadline that limits it (an acquisition's, or the end of the lease). Past
// that moment a retry is pointless: it waits until just after `bound`,
// when the core gives up.
func (c *Client) retryAt(now, bound uint64, base time.Duration) uint64 {
	last := lastSend(bound, c.rpcTimeout)
	if now >= last {
		return bound + 1
	}
	poll := time.Duration(c.cfg.Poll) * time.Millisecond
	return min(now+ceilMillis(c.budget.delay(base, poll)), last)
}
