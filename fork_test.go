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

package dynamolock_test

// Tests of the behaviour this fork changes (docs/spec.md), against DynamoDB
// Local, through the public API.

import (
	"context"
	"errors"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	dynamolock "cirello.io/dynamolock/v5"
	"github.com/aws/aws-sdk-go-v2/aws"
	"github.com/aws/aws-sdk-go-v2/service/dynamodb"
	"github.com/aws/aws-sdk-go-v2/service/dynamodb/types"
)

const forkTable = "forkLocks"

var forkTableOnce sync.Once

func forkClient(t *testing.T, svc dynamolock.DynamoDBClient, opts ...dynamolock.ClientOption) *dynamolock.Client {
	t.Helper()
	opts = append([]dynamolock.ClientOption{
		dynamolock.WithLeaseDuration(3 * time.Second),
		dynamolock.WithHeartbeatPeriod(time.Second),
	}, opts...)
	c, err := dynamolock.New(svc, forkTable, opts...)
	if err != nil {
		t.Fatal(err)
	}
	forkTableOnce.Do(func() {
		_, _ = c.CreateTable(context.Background(), forkTable)
		_, _ = c.CreateTable(context.Background(), forkTable+"Data")
	})
	t.Cleanup(func() { _ = c.Close(context.Background()) })
	return c
}

func TestForkDeleteUnsupported(t *testing.T) {
	t.Parallel()
	c := forkClient(t, dynamodb.NewFromConfig(defaultConfig(t)))
	key := randStr()
	if _, err := c.AcquireLock(context.Background(), key, dynamolock.WithDeleteLockOnRelease()); !errors.Is(err, dynamolock.ErrDeleteUnsupported) {
		t.Fatalf("WithDeleteLockOnRelease: %v", err)
	}
	l, err := c.AcquireLock(context.Background(), key, dynamolock.WithData([]byte("kept")))
	if err != nil {
		t.Fatal(err)
	}
	if ok, err := c.ReleaseLock(context.Background(), l, dynamolock.WithDeleteLock(true)); ok || !errors.Is(err, dynamolock.ErrDeleteUnsupported) {
		t.Fatalf("WithDeleteLock(true): %v %v", ok, err)
	}
	if l.IsExpired() {
		t.Fatal("a refused release ended the session")
	}
	if ok, err := c.ReleaseLock(context.Background(), l); !ok || err != nil {
		t.Fatalf("release: %v %v", ok, err)
	}
	// The item stays, marked released, with its data.
	other := forkClient(t, dynamodb.NewFromConfig(defaultConfig(t)))
	got, err := other.Get(context.Background(), key)
	if err != nil {
		t.Fatal(err)
	}
	if string(got.Data()) != "kept" || !got.IsExpired() {
		t.Fatalf("released item: data %q expired %v", got.Data(), got.IsExpired())
	}
}

func TestForkUnsafeMatchOwnerOnlyUnsupported(t *testing.T) {
	t.Parallel()
	c := forkClient(t, dynamodb.NewFromConfig(defaultConfig(t)), dynamolock.DisableHeartbeat())
	l, err := c.AcquireLock(context.Background(), randStr())
	if err != nil {
		t.Fatal(err)
	}
	if err := c.SendHeartbeat(context.Background(), l, dynamolock.UnsafeMatchOwnerOnly()); !errors.Is(err, dynamolock.ErrUnsafeMatchOwnerOnly) {
		t.Fatalf("got %v", err)
	}
}

// Fences grow with every acquisition, by any client (spec P2).
func TestForkFenceIncreases(t *testing.T) {
	t.Parallel()
	svc := dynamodb.NewFromConfig(defaultConfig(t))
	clients := []*dynamolock.Client{forkClient(t, svc), forkClient(t, svc)}
	key := randStr()
	var last uint64
	for i := range 6 {
		l, err := clients[i%2].AcquireLock(context.Background(), key)
		if err != nil {
			t.Fatal(err)
		}
		if f := l.Fence(); f <= last {
			t.Fatalf("acquisition %d: fence %d after %d", i, f, last)
		} else {
			last = f
		}
		if err := c2err(clients[i%2].ReleaseLock(context.Background(), l)); err != nil {
			t.Fatal(err)
		}
	}
}

func c2err(ok bool, err error) error {
	if err == nil && !ok {
		return errors.New("release not applied")
	}
	return err
}

// The hold window is shorter than the lease, and IsExpired follows it
// (spec 3.2).
func TestForkIsExpiredFollowsHoldWindow(t *testing.T) {
	t.Parallel()
	c := forkClient(t, dynamodb.NewFromConfig(defaultConfig(t)), dynamolock.DisableHeartbeat())
	if h := c.HoldWindow(); h >= 3*time.Second || h < 2*time.Second {
		t.Fatalf("hold window %s for a 3s lease", h)
	}
	l, err := c.AcquireLock(context.Background(), randStr())
	if err != nil {
		t.Fatal(err)
	}
	if l.IsExpired() {
		t.Fatal("expired at once")
	}
	time.Sleep(c.HoldWindow() + 50*time.Millisecond)
	if !l.IsExpired() {
		t.Fatal("still valid after the hold window")
	}
}

// A heartbeat that lands but whose answer is lost is resolved by reading the
// item (spec 3.4): upstream's U2 case. The session keeps the lock.
func TestForkHeartbeatAnswerLost(t *testing.T) {
	t.Parallel()
	svc := &interceptedDynamoDBClient{DynamoDBClient: dynamodb.NewFromConfig(defaultConfig(t))}
	c := forkClient(t, svc, dynamolock.DisableHeartbeat())
	l, err := c.AcquireLock(context.Background(), randStr())
	if err != nil {
		t.Fatal(err)
	}
	v := l.Version()
	var once sync.Once
	svc.putItemPost = func(out *dynamodb.PutItemOutput, err error) (*dynamodb.PutItemOutput, error) {
		once.Do(func() { out, err = nil, errors.New("connection reset after the write") })
		return out, err
	}
	if err := c.SendHeartbeat(context.Background(), l); err != nil {
		t.Fatal(err)
	}
	if l.Version() != v+1 || l.IsExpired() {
		t.Fatalf("version %d (was %d), expired %v", l.Version(), v, l.IsExpired())
	}
	// The next heartbeat proceeds from the resolved version.
	if err := c.SendHeartbeat(context.Background(), l); err != nil || l.Version() != v+2 {
		t.Fatalf("next heartbeat: %v, version %d", err, l.Version())
	}
}

// A heartbeat that never reached DynamoDB keeps the old lease and version;
// the next one succeeds.
func TestForkHeartbeatNotSent(t *testing.T) {
	t.Parallel()
	svc := &interceptedDynamoDBClient{DynamoDBClient: dynamodb.NewFromConfig(defaultConfig(t))}
	c := forkClient(t, svc, dynamolock.DisableHeartbeat())
	l, err := c.AcquireLock(context.Background(), randStr())
	if err != nil {
		t.Fatal(err)
	}
	v := l.Version()
	var once sync.Once
	svc.putItemPre = func(*dynamodb.PutItemInput) (bool, error) {
		send := true
		var err error
		once.Do(func() { send, err = false, errors.New("network failed") })
		return send, err
	}
	if err := c.SendHeartbeat(context.Background(), l); err != nil {
		t.Fatal(err)
	}
	if l.Version() != v {
		t.Fatalf("version %d, want %d", l.Version(), v)
	}
	if err := c.SendHeartbeat(context.Background(), l); err != nil || l.Version() != v+1 {
		t.Fatalf("next heartbeat: %v, version %d", err, l.Version())
	}
}

// A heartbeat whose outcome is unknown, resolved by a read that shows
// another owner, loses the lock.
func TestForkHeartbeatLostDuringResolution(t *testing.T) {
	t.Parallel()
	svc := &interceptedDynamoDBClient{DynamoDBClient: dynamodb.NewFromConfig(defaultConfig(t))}
	c := forkClient(t, svc, dynamolock.DisableHeartbeat())
	l, err := c.AcquireLock(context.Background(), randStr())
	if err != nil {
		t.Fatal(err)
	}
	svc.putItemPost = func(*dynamodb.PutItemOutput, error) (*dynamodb.PutItemOutput, error) {
		return nil, errors.New("timeout")
	}
	svc.getItemPost = func(out *dynamodb.GetItemOutput, err error) (*dynamodb.GetItemOutput, error) {
		if out != nil && out.Item != nil {
			out.Item["ownerId"] = &types.AttributeValueMemberN{Value: "42"}
		}
		return out, err
	}
	err = c.SendHeartbeat(context.Background(), l)
	if !errors.As(err, new(*dynamolock.LockNotGrantedError)) || !l.IsExpired() {
		t.Fatalf("got %v, expired %v", err, l.IsExpired())
	}
}

// A heartbeat that cannot be resolved before the lease runs out ends the
// session (spec 3.3).
func TestForkHeartbeatUnresolvedExpires(t *testing.T) {
	t.Parallel()
	svc := &interceptedDynamoDBClient{DynamoDBClient: dynamodb.NewFromConfig(defaultConfig(t))}
	c := forkClient(t, svc, dynamolock.DisableHeartbeat())
	l, err := c.AcquireLock(context.Background(), randStr())
	if err != nil {
		t.Fatal(err)
	}
	svc.putItemPost = func(*dynamodb.PutItemOutput, error) (*dynamodb.PutItemOutput, error) {
		return nil, errors.New("timeout")
	}
	svc.getItemPost = func(*dynamodb.GetItemOutput, error) (*dynamodb.GetItemOutput, error) {
		return nil, errors.New("unreachable")
	}
	start := time.Now()
	err = c.SendHeartbeat(context.Background(), l, dynamolock.HeartbeatRetries(0, 50*time.Millisecond))
	if !errors.As(err, new(*dynamolock.LockNotGrantedError)) || !l.IsExpired() {
		t.Fatalf("got %v, expired %v", err, l.IsExpired())
	}
	if d := time.Since(start); d > 3*time.Second {
		t.Fatalf("resolution ran %s, past the lease", d)
	}
}

// A heartbeat whose condition fails against another session's write loses
// the lock.
func TestForkHeartbeatConflictLoses(t *testing.T) {
	t.Parallel()
	svc := &interceptedDynamoDBClient{DynamoDBClient: dynamodb.NewFromConfig(defaultConfig(t))}
	c := forkClient(t, svc, dynamolock.DisableHeartbeat())
	l, err := c.AcquireLock(context.Background(), randStr())
	if err != nil {
		t.Fatal(err)
	}
	svc.putItemPost = func(*dynamodb.PutItemOutput, error) (*dynamodb.PutItemOutput, error) {
		return nil, &types.ConditionalCheckFailedException{Message: aws.String("ccf")}
	}
	err = c.SendHeartbeat(context.Background(), l)
	if !errors.As(err, new(*dynamolock.LockNotGrantedError)) {
		t.Fatalf("got %v", err)
	}
}

// Fenced writes apply only while the item names the session, whatever the
// clocks say (spec P3): a holder whose lease has lapsed and been taken over
// is rejected by DynamoDB, though it still holds its Lock.
func TestForkFencedWrite(t *testing.T) {
	t.Parallel()
	svc := dynamodb.NewFromConfig(defaultConfig(t))
	c1 := forkClient(t, svc, dynamolock.DisableHeartbeat())
	c2 := forkClient(t, svc)
	key := randStr()
	put := func(v string) []types.TransactWriteItem {
		return []types.TransactWriteItem{{Put: &types.Put{
			TableName: aws.String(forkTable + "Data"),
			Item: map[string]types.AttributeValue{
				"key":   &types.AttributeValueMemberS{Value: key},
				"value": &types.AttributeValueMemberS{Value: v},
			},
		}}}
	}
	l1, err := c1.AcquireLock(context.Background(), key)
	if err != nil {
		t.Fatal(err)
	}
	if out, err := c1.FencedWrite(context.Background(), l1, put("one")); out != dynamolock.FencedApplied {
		t.Fatalf("holder's fenced write: %v %v", out, err)
	}
	if _, err := c1.FencedWrite(context.Background(), l1, []types.TransactWriteItem{{Put: &types.Put{
		TableName: aws.String(forkTable), Item: map[string]types.AttributeValue{}}}}); !errors.Is(err, dynamolock.ErrFencedLockTable) {
		t.Fatalf("write to the lock table: %v", err)
	}
	// c1 stops renewing; c2 waits out the lease and takes over.
	l2, err := c2.AcquireLock(context.Background(), key)
	if err != nil {
		t.Fatal(err)
	}
	if l2.Fence() <= l1.Fence() {
		t.Fatalf("fence %d after %d", l2.Fence(), l1.Fence())
	}
	if out, err := c1.FencedWrite(context.Background(), l1, put("stale")); out != dynamolock.FencedRejected || err != nil {
		t.Fatalf("stale holder's fenced write: %v %v", out, err)
	}
	if out, err := c2.FencedWrite(context.Background(), l2, put("two")); out != dynamolock.FencedApplied {
		t.Fatalf("new holder's fenced write: %v %v", out, err)
	}
	got, err := svc.GetItem(context.Background(), &dynamodb.GetItemInput{
		TableName: aws.String(forkTable + "Data"), ConsistentRead: aws.Bool(true),
		Key: map[string]types.AttributeValue{"key": &types.AttributeValueMemberS{Value: key}},
	})
	if err != nil {
		t.Fatal(err)
	}
	if v := got.Item["value"].(*types.AttributeValueMemberS).Value; v != "two" {
		t.Fatalf("data %q", v)
	}
}

// A client never waits less than a holder promised (spec 3.1, A2).
func TestForkLeaseMismatch(t *testing.T) {
	t.Parallel()
	svc := dynamodb.NewFromConfig(defaultConfig(t))
	long := forkClient(t, svc, dynamolock.WithLeaseDuration(20*time.Second))
	short := forkClient(t, svc)
	key := randStr()
	if _, err := long.AcquireLock(context.Background(), key); err != nil {
		t.Fatal(err)
	}
	_, err := short.AcquireLock(context.Background(), key)
	if _, ok := errors.AsType[*dynamolock.LeaseMismatchError](err); !ok {
		t.Fatalf("got %v", err)
	}
}

// An item in upstream's format, or otherwise undecodable, is an error, not
// a free lock (spec P10).
func TestForkUndecodableItemFailsClosed(t *testing.T) {
	t.Parallel()
	svc := dynamodb.NewFromConfig(defaultConfig(t))
	c := forkClient(t, svc)
	key := randStr()
	_, err := svc.PutItem(context.Background(), &dynamodb.PutItemInput{
		TableName: aws.String(forkTable),
		Item: map[string]types.AttributeValue{
			"key":                 &types.AttributeValueMemberS{Value: key},
			"ownerName":           &types.AttributeValueMemberS{Value: "upstream"},
			"recordVersionNumber": &types.AttributeValueMemberS{Value: "abc"},
		},
	})
	if err != nil {
		t.Fatal(err)
	}
	_, err = c.AcquireLock(context.Background(), key)
	if _, ok := errors.AsType[*dynamolock.DecodeError](err); !ok {
		t.Fatalf("got %v", err)
	}
}

// Sessions of one client on one key compete like different clients': at
// most one holds the lock at a time.
func TestForkSessionsOfOneClient(t *testing.T) {
	t.Parallel()
	c := forkClient(t, dynamodb.NewFromConfig(defaultConfig(t)))
	key := randStr()
	var holders, maxHolders atomic.Int32
	var wg sync.WaitGroup
	for range 5 {
		wg.Go(func() {
			l, err := c.AcquireLock(context.Background(), key,
				dynamolock.WithAdditionalTimeToWaitForLock(20*time.Second),
				dynamolock.WithRefreshPeriod(50*time.Millisecond))
			if err != nil {
				t.Error(err)
				return
			}
			n := holders.Add(1)
			for {
				m := maxHolders.Load()
				if n <= m || maxHolders.CompareAndSwap(m, n) {
					break
				}
			}
			time.Sleep(20 * time.Millisecond)
			holders.Add(-1)
			if err := c2err(c.ReleaseLock(context.Background(), l)); err != nil {
				t.Error(err)
			}
		})
	}
	wg.Wait()
	if maxHolders.Load() != 1 {
		t.Fatalf("%d sessions held the lock at once", maxHolders.Load())
	}
}
