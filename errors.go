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
	"errors"
	"fmt"
	"time"
)

// ErrReadOnlyLockHeartbeat indicates that the given *Lock is not really a lock,
// but a read-only copy from a Get call.
var ErrReadOnlyLockHeartbeat = errors.New("cannot send heartbeats to a read-only lock")

// ErrClientClosed reports the client cannot be used because it is already
// closed.
var ErrClientClosed = errors.New("client already closed")

// ErrInvalidConfig reports a configuration New rejects (docs/spec.md
// section 4).
var ErrInvalidConfig = errors.New("dynamolock: invalid configuration")

// ErrDeleteUnsupported reports a request to delete a lock item, which would
// restart its version and break the fencing token (docs/spec.md 1.2).
var ErrDeleteUnsupported = errors.New("dynamolock: deleting lock items is not supported")

// ErrUnsafeMatchOwnerOnly reports a heartbeat conditioned on the owner alone,
// which is not supported (docs/spec.md P4).
var ErrUnsafeMatchOwnerOnly = errors.New("dynamolock: UnsafeMatchOwnerOnly is not supported")

// ErrNotReleased reports a release that waited for an unresolved heartbeat
// until the lease ran out: nothing was written, and the lock expires on its
// own.
var ErrNotReleased = errors.New("dynamolock: release not written; the lock expires on its own")

// TimeoutError indicates that the dynamolock gave up acquiring the lock. It
// holds the length of the attempt that resulted in the error.
type TimeoutError struct {
	Age time.Duration
}

func (e *TimeoutError) Error() string {
	return fmt.Sprintf("timeout: %s", e.Age)
}

// LockNotGrantedError indicates that an AcquireLock call has failed to
// establish a lock because of its current lifecycle state.
type LockNotGrantedError struct {
	msg   string
	cause error
}

func (e *LockNotGrantedError) Error() string {
	msg := e.msg
	if e.cause != nil {
		msg += ": " + e.cause.Error()
	}
	return msg
}

// Unwrap reveals the underlying cause why the lock was not granted.
func (e *LockNotGrantedError) Unwrap() error {
	return e.cause
}

// LeaseMismatchError reports a lock item whose lease is longer than this
// client's: waiting this client's lease could take the lock while its holder
// still trusts it (docs/spec.md 3.1, A2).
type LeaseMismatchError struct {
	RecordMs     uint64
	ConfiguredMs uint64
}

func (e *LeaseMismatchError) Error() string {
	return fmt.Sprintf("dynamolock: lock item's lease (%dms) is longer than this client's (%dms)",
		e.RecordMs, e.ConfiguredMs)
}
