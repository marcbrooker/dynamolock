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
	"time"
)

// SendHeartbeatOption allows to proceed with Lock content changes in the
// heartbeat cycle.
type SendHeartbeatOption func(*sendHeartbeatOptions)

type sendHeartbeatOptions struct {
	data           []byte
	deleteData     bool
	retriesWait    time.Duration
	matchOwnerOnly bool
}

// DeleteData removes the Lock data on heartbeat.
func DeleteData() SendHeartbeatOption {
	return func(o *sendHeartbeatOptions) {
		o.deleteData = true
	}
}

// ReplaceHeartbeatData overrides the content of the Lock in the heartbeat cycle.
func ReplaceHeartbeatData(data []byte) SendHeartbeatOption {
	return func(o *sendHeartbeatOptions) {
		o.deleteData = false
		o.data = data
	}
}

// HeartbeatRetries sets the first wait between the reads that resolve a
// heartbeat whose outcome is unknown (docs/spec.md 3.4); 0 means the
// client's WithRetryBackoff. Later waits back off, budgeted by the client's
// retry token bucket. The heartbeat is resolved until it is known to have
// landed or not, or the lease runs out; retries is ignored.
func HeartbeatRetries(retries int, wait time.Duration) SendHeartbeatOption {
	_ = retries
	return func(o *sendHeartbeatOptions) {
		o.retriesWait = wait
	}
}

// UnsafeMatchOwnerOnly is not supported: a heartbeat conditioned on the owner
// alone could renew another session's record (docs/spec.md P4).
// SendHeartbeat returns ErrUnsafeMatchOwnerOnly.
func UnsafeMatchOwnerOnly() SendHeartbeatOption {
	return func(o *sendHeartbeatOptions) {
		o.matchOwnerOnly = true
	}
}

// SendHeartbeat renews the given lock. If the client heartbeats (a heartbeat
// period above zero), this method is unnecessary; with DisableHeartbeat it
// must be called within the hold window to keep the lock. It returns a
// *LockNotGrantedError if the lock was lost. The given context is passed down
// to the underlying dynamoDB calls.
func (c *Client) SendHeartbeat(ctx context.Context, lockItem *Lock, opts ...SendHeartbeatOption) error {
	if c.isClosed() {
		return ErrClientClosed
	}
	sho := &sendHeartbeatOptions{}
	for _, opt := range opts {
		opt(sho)
	}
	if sho.matchOwnerOnly {
		return ErrUnsafeMatchOwnerOnly
	}
	if lockItem == nil || lockItem.client == nil || lockItem.readOnly {
		return ErrReadOnlyLockHeartbeat
	}
	if lockItem.client != c {
		return ErrOwnerMismatched
	}
	if err := ctx.Err(); err != nil {
		return err
	}
	rep := lockItem.request(ctx, lockRequest{heartbeat: sho})
	if errors.Is(rep.err, ErrLockAlreadyReleased) {
		return &LockNotGrantedError{msg: "cannot send heartbeat because lock is not granted"}
	}
	return rep.err
}
