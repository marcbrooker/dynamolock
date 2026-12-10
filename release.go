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

import "context"

// ReleaseLockOption provides options for releasing a lock when calling the
// releaseLock() method. This class contains the options that may be configured
// during the act of releasing a lock.
type ReleaseLockOption func(*releaseLockOptions)

// WithDeleteLock(true) is not supported: deleting the item restarts its
// version and breaks the fencing token (docs/spec.md 1.2). ReleaseLock then
// returns ErrDeleteUnsupported. The item stays, marked released.
func WithDeleteLock(deleteLock bool) ReleaseLockOption {
	return func(opt *releaseLockOptions) {
		opt.deleteLock = deleteLock
	}
}

// WithDataAfterRelease is the new data to persist to the lock. If the data is
// nil, then the lock client will keep the data as-is and not change it.
func WithDataAfterRelease(data []byte) ReleaseLockOption {
	return func(opt *releaseLockOptions) {
		opt.data = data
	}
}

// ReleaseLock ends the session and marks the item released, so the next
// acquirer need not wait out the lease (docs/spec.md 3.3). The client stops
// treating the lock as held before it sends the release. It returns true if
// the release was written, and false if the lock was already lost or
// released, or the release's outcome is unknown; the lock then expires on its
// own. Stop acting on the lock before calling it.
func (c *Client) ReleaseLock(ctx context.Context, lockItem *Lock, opts ...ReleaseLockOption) (bool, error) {
	if c.isClosed() {
		return false, ErrClientClosed
	}
	options := &releaseLockOptions{}
	for _, opt := range opts {
		opt(options)
	}
	if lockItem == nil {
		return false, ErrCannotReleaseNullLock
	}
	if options.deleteLock {
		return false, ErrDeleteUnsupported
	}
	if lockItem.client != c || lockItem.readOnly {
		return false, ErrOwnerMismatched
	}
	return lockItem.release(ctx, options)
}
