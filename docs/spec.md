# dynamolock, proof-based fork: properties, assumptions, protocol

Status: 2026-12-10, written before the implementation as the fixed target
for the core, the proofs, the simulation and the Veil model.

This fork of [cirello.io/dynamolock](https://github.com/cirello-io/dynamolock)
keeps its public Go API where the API can be given a provable meaning, and
replaces the lock protocol underneath it with the one
[marcbrooker/lease-client](https://github.com/marcbrooker/lease-client)
verifies (its `docs/spec.md`, section 3). Every place this fork changes
upstream behaviour is marked **(change)**, and section 7 lists the upstream
problems that motivate the changes.

The verification story follows lease-client's layers, with Go in place of
Rust:

| Layer | Where | What it establishes |
|---|---|---|
| Spec | this file | properties P1-P10, assumptions A1-A10, the protocol |
| Decision core | `internal/core` | sans-IO Go: `Step(cfg, me, state, event, now, nonce) -> (state, command)` |
| Core in Lean | `verification/goose` | the core translated by Goose (Perennial, Lean branch), with Hoare-triple proofs |
| Workload | `sim_test.go`, `internal/sim` | a self-checking workload (SCW) run as a seeded simulation (`docs/simulation.md`) |
| Protocol model | `verification/veil` | Veil model of sessions, a linearizable store, real time and faults (`docs/veil-model.md`) |
| Refinement | `verification/refinement` | the core's step function implements the Veil model's session (`docs/refinement.md`) |

Layer tags used below: **G** is a Lean proof about the Goose translation of
the Go core, **V** is the Veil model (model checks and inductive
invariants), **R** is the refinement from G to V, **S** is the
deterministic simulation and its self-checking workload, **T** is tests
against DynamoDB Local and the real service.

## 1. System model

### 1.1 Participants

- **Clients.** A `*dynamolock.Client` holds any number of lock sessions,
  on any keys; concurrent `AcquireLock` calls for one key make one session
  each, which compete like different clients' sessions. Each session is a
  sequential state machine, the core, driven by the client. Sessions of one
  client share its owner id: the core tells them apart by fence and nonce,
  never by owner id alone (every holder check compares the fence, and every
  "this write is mine" check compares the nonce). A process can crash at any point and restart with no
  memory. It can pause for an unbounded time (garbage collection, VM
  preemption, a blocked goroutine) unless an assumption below bounds the
  pause.
- **Lock sessions.** Each successful acquisition starts a session,
  identified by `(owner, fence)`. `fence` is unique per acquisition of a key
  (2.2), so the pair is unique.
- **The store.** One single-region DynamoDB table holding one item per lock
  key (and sort key, when `WithSortKey` is used).
- **The network.** Requests and responses may be delayed arbitrarily, lost,
  or duplicated by the AWS SDK's retries. A request whose response never
  arrives may still be applied later, after the client has moved on.

### 1.2 The lock record **(change)**

Upstream stores `ownerName`, `leaseDuration` (a Go duration string),
`recordVersionNumber` (a random string), `isReleased`, `data` and any
additional attributes. The fork's item:

| Attribute | DynamoDB type | Meaning |
|---|---|---|
| partition key (default `key`) | S | Lock name. |
| sort key (optional) | S | Fixed per client (`WithSortKey`), as upstream. |
| `ownerId` | N | Random 63-bit id of the client that last acquired the lock, 1 to 2^63-1. The protocol's identity. |
| `ownerName` | S | The client's `WithOwnerName` value, or its id in decimal. Informational only. |
| `fence` | N | Version at which the current session acquired the lock: the fencing token. |
| `version` | N | Incremented by every write. Waiters watch it to detect a live holder. Replaces the random `recordVersionNumber`. |
| `leaseMs` | N | The lease, in milliseconds, the holder promises to heartbeat within. Replaces `leaseDuration`. |
| `released` | BOOL | The holder released the lock. Replaces the presence-only `isReleased`. |
| `writer` | N | Random nonce of the request that produced this version, 0 to 2^63-1. Resolves ambiguous outcomes (3.4). |
| `data` | B | The user payload (`WithData`, `ReplaceHeartbeatData`, `WithDataAfterRelease`), as upstream. Not read by the protocol. |
| additional attributes | any | As upstream (`WithAdditionalAttributes`); they may not use the names above. Not read by the protocol. |

All numbers are non-negative and at most 2^63-1. The codec rejects an item
with any protocol attribute missing, of the wrong type or out of range,
instead of substituting a default (P10).

Invariant of the encoding: `fence <= version`, and `fence == version` right
after an acquisition.

The protocol never deletes an item. **(change)** Upstream can delete the
item on release (`WithDeleteLockOnRelease`, `WithDeleteLock(true)`); a
deleted item restarts `version` at 1 and breaks fence monotonicity (P2).
In the fork these options return `ErrDeleteUnsupported`.

The fork does not read upstream's format: an item without `version` and
`fence` fails to decode, and the client reports an error instead of taking
the lock (P10). Upstream clients and fork clients must not share a table.

### 1.3 The abstract store interface

The driver (the exported `Client`) reaches DynamoDB only through the
existing `DynamoDBClient` interface, extended for fenced writes by an
optional interface (3.5). The core sees three operations:

```text
read(key)                          -> Record | Absent | Transient | Fatal
cas(key, expect: Version|Absent, new: Record)
                                   -> Ok
                                    | Conflict(current: Record | Absent)
                                    | Unknown
                                    | Fatal
fenced(guard: (key, owner, fence), items)
                                   -> Applied | Rejected | Retry | Unknown | Fatal
```

- `read` is `GetItem` with `ConsistentRead=true`, as upstream. It is
  linearizable (A5).
- `cas` is `PutItem` of the whole item with condition
  `version = :expect` (or `attribute_not_exists(<partition key>)` for
  `Absent`) and `ReturnValuesOnConditionCheckFailure=ALL_OLD`. It applies
  `new` atomically exactly when the condition holds, and is linearizable.
  The user payload and additional attributes ride along in the item; the
  core decides only the protocol attributes.
- `Conflict` means the write was definitely not applied and carries the item
  as it was when the condition failed. The driver reports `Conflict` only
  for a `ConditionalCheckFailedException` whose `ALL_OLD` item fails the
  condition (`core.ConditionHolds` is false). An `ALL_OLD` item that
  satisfies the condition, or a conflict with no item for an `Absent`
  expectation, is reported as `Unknown`. This mapping is `core.CasEvent`
  (and `core.ReadEvent` for reads), proved in Lean to return its model, and
  `DynamoLockRefinement/Driver.lean` proves the events satisfy the
  refinement's `E` given DynamoDB's semantics above.
- `Unknown` means the write may or may not have been applied, now or at
  any later time. It is every error other than a failed condition, unless the
  request certainly did not reach DynamoDB (a request that failed to sign or
  serialize) or certainly cannot succeed (`Fatal`: missing table, access
  denied, validation error). Timeouts, dropped connections, server errors
  and throttling after the SDK's own retries are `Unknown`.
- `fenced` is `TransactWriteItems` with the caller's items plus a
  `ConditionCheck` on the lock item: `ownerId = :me AND fence = :fence AND
  released = false`. It is serializable with every `cas` on the lock item.

The SDK's retries are left on. They duplicate requests, which the protocol
tolerates by resolving conflicts through `writer` (A8).

### 1.4 The clock **(change)**

The core reads time only as an argument, in whole milliseconds. The driver
supplies it from `CLOCK_MONOTONIC_RAW` on Linux, which NTP does not adjust,
and from Go's monotonic `time.Now()` reading elsewhere. Upstream uses
`time.Now()` and `time.Since` throughout, which on Linux is
`CLOCK_MONOTONIC`: NTP slews it, chrony by up to 83,333 ppm by default
(`maxslewrate`), far outside any sensible clock-rate bound. Tests and the
simulation supply their own clock through a test hook (A1 is then theirs to
honour).

## 2. Properties

Each property names the layers that establish it.

### P1. Mutual exclusion (timing-dependent) — V, R, S

At any real time, at most one client holds a session for a key *and* judges
its lease valid: `Lock.IsExpired()` returns false, or equivalently the core's
`IsValid` is true. This holds only under assumptions A1-A4. It is the
property most users think they are getting, and the one most likely to fail
in production, because A3 (bounded pauses) is routinely violated.

**(change)** Upstream's `IsExpired()` is false for a full lease after the
holder's last write was sent, and a waiter takes over a full lease after its
read. With any clock-rate error, or any delay between the check and the
action it guards, the two windows overlap (section 7, U1).

Evidence: the Veil P1 module proves mutual exclusion in the discrete-clock
model at every size. `Proof/Clocks.lean` proves, over drifting clocks read
in whole milliseconds, that the hold window the Go code computes (3.2) is
short enough that a holder's valid action precedes any takeover. The link
between the two, that the discrete clock abstracts every real-time run, is
argued, not proved.

### P2. Fence monotonicity (unconditional) — V, R, S

If session S2 acquires a key after session S1 did, `S2.fence > S1.fence`.
The stored `fence` never decreases. No timing assumption: it needs only A5
(linearizable `read` and `cas`) and A7 (no deletes). **(change)** Upstream
has no fencing token.

### P3. Fenced writes are totally ordered (unconditional) — V, R, S

Every `fenced` write that succeeds was issued by the session the store named
as owner when the write took effect. The fences of successful `fenced`
writes, in commit order, are non-decreasing. Once a later session has
acquired the lock, no `fenced` write from an earlier session succeeds. This
gives mutual exclusion for data in the same DynamoDB account and region,
independent of clocks and pauses. **(change)** New API (3.5).

### P4. Only the owner renews or releases — V, R

A `cas` that sets `released` or increments `version` without changing
`fence` succeeds only when issued by the session the item names.
**(change)** Upstream's `UnsafeMatchOwnerOnly` heartbeat matches on the
owner name alone; it is removed (section 7, U4).

### P5. No spurious loss — V, R, S

If a client concludes it has lost (or failed to acquire) a lock because of a
`Conflict`, the store does not, at that moment, hold a write by a request the
client still tracks. In particular a client does not discard a lock it holds
because an SDK retry of its own heartbeat failed its condition against the
first attempt. Narrowed as in lease-client (its P5): a write from an attempt
the client gave up on, from before a crash, or older than the one tracked
pending write, can land and name the client. An acquiring client then waits
out one lease and takes the lock back from itself; a holder recognises any
write of its own session and keeps the lock.

### P6. Ambiguous outcomes converge — G, V

After `Unknown`, the client either learns the true outcome by reading the
item (comparing `ownerId`, `fence` and `writer`) or keeps treating the lock
as possibly held by itself until the lease could have expired. It never
assumes an `Unknown` write failed and acts on that assumption in a way that
could violate P1-P5.

### P7. Conservative lease timing — G, V

- The holder's lease runs from the local time it **sent** the write that
  produced the current version, not from when the response arrived.
- A waiter's timer runs from the local time it **received** the read that
  showed the version.
- When a write's outcome is resolved by a read (3.4), the lease runs from the
  send time of the request whose nonce is in `writer`, not from the most
  recent request. **(change)** Upstream's heartbeat retry dates the lease
  from the retry (section 7, U2).

### P8. Acquire returns by its deadline — G (per step), S

`AcquireLock` returns no later than its deadline plus one `rpc_timeout` on
the local clock. The deadline is the start time plus
`WithAdditionalTimeToWaitForLock` (default 1 s, as upstream) plus one lease.
(Upstream adds the lease only once the first read finds the lock held; the
fork always adds it, which differs only when a free lock's writes keep
failing.) With `FailIfLocked` the deadline omits the lease, and a held lock
ends the call at once (the core's `NoWait`). A context cancelled earlier
ends the call earlier, as upstream.

### P9. Holder-crash progress (bounded liveness) — G (one waiter), S

If the holder crashes and one waiter keeps trying, the waiter acquires
within `lease * (1+ρ)/(1-ρ) + poll + 2 * rpc_timeout` of local time,
assuming the store answers within `rpc_timeout`. The waiter polls once per
`WithRefreshPeriod` (default the heartbeat period), so that is `poll`.

### P10. Encoding round-trips and fails closed — T, S

`decode(encode(r)) == r` for every record. `decode` rejects an item with a
missing, mistyped or out-of-range protocol attribute. A waiter that reads an
undecodable item returns an error and does not take the lock.
**(change)** Upstream reads a missing `leaseDuration` as a zero lease, so an
item without one can be taken at once (section 7, U5).

## 3. The protocol

The protocol is lease-client's (its spec section 3), restated here with
dynamolock's names. Constants shared by every client of a key: lease `L`,
clock-rate error bound `ρ`, pause bound `δ`.

### 3.1 Acquire

1. Read the item. Record the local time `t_obs` **after** the response
   arrives.
2. If absent or `released`: `cas(expect = observed version or Absent,
   new = {ownerId: me, fence: v+1, version: v+1, released: false, writer: n})`,
   recording send time `t_send(n)`.
3. If a read shows the item written by this attempt's pending nonce (a write
   that returned `Unknown` and landed later), the client holds the lock with
   lease start `t_send` of that write, as in 3.4. Otherwise, if held by
   someone else at version `v`: wait, re-reading every poll interval. If the
   version changes, restart the timer from the new read. Once local time
   `t_obs + L` has passed with the version unchanged, `cas(expect = v,
   new = {ownerId: me, fence: v+1, ...})`. `L` is the record's `leaseMs`; a
   record whose `leaseMs` is longer than this client's lease is an error
   (`ErrLeaseMismatch`), so a client never waits less than a holder promised.
4. On `Ok`, the client holds the lock with lease start `t_send(n)`.
5. On `Conflict(current)`: if `current.writer` is one of this attempt's
   outstanding nonces and `current` names this client, unreleased, treat it
   as `Ok` with lease start `t_send(current.writer)` (P5). Otherwise go to
   step 2 with `current` as the observation, timed from now.
6. On `Unknown`: read and resolve as in 3.4.
7. Give up once local time passes the deadline (P8).

`FailIfLocked` gives up at step 3 instead of waiting.

### 3.2 Holding and heartbeats

The holder judges its lease valid while local elapsed time since lease start
is at most `H`, the largest whole number of milliseconds with

```text
(H + 1) / (1 - ρ) + δ  <=  (L - 1) / (1 + ρ)
```

for `L` and `δ` in whole milliseconds (`δ` rounded up). The derivation is
lease-client's (its spec 3.2): the left side bounds, in real time, how long
after a write is sent its holder may still act; the right side bounds how
soon after the write lands a waiter can take over.

**Proved (G).** `DynamoLock/Proof/Clocks.lean` (kernel-checked, standard
axioms only) shows why that inequality is enough, for the fork's own
`isValid`, `mayWrite` and the `H` that `holdWindow` computes
(`holdWindow_spec`; `Proof/Core.lean` ties it to the Go `HoldWindow`). A clock
is any function from real time to local time whose rate stays within
`[1-ρ, 1+ρ]` (A1), read in whole milliseconds. If the holder's `isValid`
allowed an action that takes effect at most `δ` after the check (A3), and a
waiter's `mayWrite` let it take over, then the action took effect before the
takeover, provided the waiter's timer for the holder's version started no
earlier than the write was sent (A4/P7). The same file shows the bound is
tight at its edge: with `L = 10`, `δ = 0`, `ρ = 0`, `H = 8` satisfies the
inequality and `H = 9` does not, and with `H = 9` a waiter 0.999 ms ahead
takes over at 9.001 ms while the holder acts at 9.5 ms. This is lease-client's
`LockCore/Clocks.lean`, restated without Mathlib: real and local time are
integer ticks of `1/S` ms for an arbitrary resolution `S ≥ 1` (a theorem for
every `S`, not for one), and `ρ` stays the integer `ppm / 10^6`. The
limit: the points and clock readings lie on that `1/S` grid, so the proof
covers every finite grid, not a clock with irrational readings.
**Not proved:** that the Veil model's single discrete clock, with
`holdMax = H` and `waitMin = L`, describes every such real-time run. The
theorem is the inequality that abstraction rests on, not the abstraction.

`Lock.IsExpired()` is `!IsValid`. `Lock.IsAlmostExpired()` and the session
monitor measure the danger zone against `H`, not `L` **(change)**: the
callback runs once the remaining hold window is at most the monitor's
`safeTime`.

A heartbeat is `cas(expect = my version, new = same owner and fence,
version + 1, writer: n)`. Its lease start is `t_send(n)` on `Ok`. While a
heartbeat is outstanding the holder keeps its previous lease start. The
background heartbeat runs every `WithHeartbeatPeriod`; with
`DisableHeartbeat`, `SendHeartbeat` sends one. `ReplaceHeartbeatData` and
`DeleteData` change the payload carried by the heartbeat's item.
`HeartbeatRetries(n, wait)` sets the wait between the reads that resolve a
heartbeat whose outcome is unknown (3.4); `n` is ignored, because the
session resolves until the heartbeat is known to have landed or not, or the
lease runs out.

### 3.3 Release

The holder stops treating the lock as held **before** sending the release:
`cas(expect = my version, new = released: true, version + 1)`. Any outcome
ends the session. `ReleaseLock` returns `true` if the release was written
(`Ok`), and `false` if the lock was already lost, the release conflicted, or
its outcome is unknown (the lock then expires on its own).

A release requested while a heartbeat is unresolved waits for the
resolution, but only while the lease is valid. If the heartbeat is still
unresolved when the lease runs out, the client sends no release; the lock
expires on its own. A heartbeat still unresolved when the lease runs out
ends the session (`Expired`).

`Client.Close` releases every session, as upstream.

### 3.4 Resolving `Unknown`

Read the item.

- If `ownerId/fence` name this session and `writer` is one of this session's
  outstanding nonces: the write (or an earlier duplicate) landed. The lease
  starts at `t_send(writer)`.
- If `ownerId/fence` name this session but `version` is still the expected
  one: the write has not landed yet and may land later. Keep the old lease
  start, keep tracking the write as the one pending write, and send the next
  heartbeat with a fresh nonce. For an acquire that has not landed, decide
  again as in 3.1 steps 2 and 3, from what the read showed, with the write
  still tracked as pending.
- If `ownerId/fence` name this session, unreleased, at a later version not
  written by a tracked nonce: an untracked write of this session landed. It
  was sent after the write that produced the version the holder knew, so the
  holder keeps the lock at the new version with the old lease start.
- Otherwise the session is lost (heartbeat) or the acquire did not succeed.

### 3.5 Fenced writes **(change)**

`Lock.Fence()` returns the session's fencing token.
`Client.FencedWrite(ctx, lock, items)` runs `TransactWriteItems` with the
caller's items and a `ConditionCheck` on the lock item (1.3). It requires the
`DynamoDBClient` to also implement `TransactWriteItems` (the optional
`TransactionalDynamoDBClient` interface; `*dynamodb.Client` does), refuses
items that write the lock table, and returns a `FencedOutcome`: `Applied`,
`Rejected` (the lock item no longer names the session: stop), `Retry`
(nothing applied, for another reason), `Unknown` (may apply now or later)
or `Fatal`. A fenced write does not depend on the lease being valid.

Resources outside DynamoDB can use the fence themselves, rejecting any
request whose fence is lower than the largest they have seen. That check is
outside this library.

## 4. Configuration **(change)**

| Option | Default | Meaning |
|---|---|---|
| `WithLeaseDuration` | 20 s | `L`. At most 1 hour, a whole number of ms. |
| `WithHeartbeatPeriod` | 5 s | how often the holder renews |
| `WithMaxClockRateError` | 1,000 ppm | `ρ` (A1) |
| `WithMaxPause` | 2 s, or a tenth of the lease if shorter | `δ` (A3) |
| `WithRPCTimeout` | 2 s, or a tenth of the lease if shorter | timeout for one store request |
| `WithRefreshPeriod` (acquire) | heartbeat period | how often a waiter re-reads |
| `WithRetryBackoff` | 100 ms | first wait before retrying a request that got no answer |

**Retries.** A request that gets no answer (timeout, throttling, server
error) is retried after a backoff that doubles per consecutive failure of
the client, up to the poll period, jittered between half and all of it.
Retries are budgeted by a per-client token bucket
([Brooker, 2022](https://brooker.co.za/blog/2022/02/28/retries.html)):
each answered request deposits a tenth of a token, up to ten tokens; each
retry spends one; with the bucket empty, a retry waits a whole poll
period. A retry goes out no later than one `rpc_timeout` before the
deadline that bounds it (the acquisition's, or the lease's end); past that,
the client waits for the deadline instead. A write sent again after an
`Unknown` one is paced the same way. This is timing only, decided in the
driver: the core still decides what is sent, and dates a lease from its
decision, which is earlier than a delayed send.

`New` rejects a configuration unless a hold window `H` exists, `ρ` is below
10^6 ppm, every period is at least 1 ms, and
`(max(heartbeat, rpc_timeout) + rpc_timeout) / (1 - ρ) < H`, so a renewal
answered within its timeout extends the lease before it lapses. Upstream's
rule, lease at least twice the heartbeat period, is replaced by this one.
The 1-hour cap keeps the hold-window arithmetic within `uint64`.

## 5. Assumptions

| # | Assumption | Needed by | How it could fail |
|---|---|---|---|
| A1 | Each client's clock runs at a rate within `[1-ρ, 1+ρ]` of real time. | P1, P9 | Suspended VMs; a clock other than the one in 1.4. |
| A2 | `L`, `ρ` and `δ` are the same for every client of a key. | P1 | Clients deployed with different configurations. A longer recorded `leaseMs` is detected (3.1). |
| A3 | Between `IsExpired() == false` and the effect of the action it guards, at most `δ` real time passes. | P1 only | GC pauses, preemption, slow I/O. P2 and P3 do not need it. |
| A4 | The holder measures from send time and waiters from receive time (P7). | P1 | Implementation bug; established by G and V. |
| A5 | `read` and `cas` are linearizable on a single item. | all | Global tables; reads without `ConsistentRead`. |
| A6 | `fenced` is serializable with every `cas` on the lock item. | P3 | — (DynamoDB transactions are serializable.) |
| A7 | Lock items are never deleted or rewritten by anything but this protocol while a session or fenced resource might still use their fence. | P2, P3 | Table TTL, cleanup jobs, upstream clients on the same table. |
| A8 | SDK retries are disabled for `cas`, or the client resolves `Conflict` by `writer` (3.1 step 5). | P5 | — (the core does the latter). |
| A9 | Nonces are unique per request. | P5-P7 | Weak randomness. The driver draws 63 bits from `crypto/rand`. |
| A10 | Owner ids are unique per client. | P1-P5 | `WithOwnerID` in tests; a client copied across `fork` (not possible in Go). Drawn from `crypto/rand`. |

## 6. The self-checking workload

Following the self-checking-workload approach of Holt
([arXiv:2612.15270](https://arxiv.org/abs/2612.15270)), the top-level
correctness statement is also written as an executable Go program,
`sim_test.go` with `internal/sim` (described in `docs/simulation.md`). It
runs clients with drifting clocks on one key against a simulated
linearizable DynamoDB, through the public API; they acquire, act, renew,
issue fenced writes and release, are partitioned and crash, and the
workload fails if:

- a session acts (after `IsExpired() == false`, within `δ`) after a later
  session's acquisition was applied (P1);
- an acquisition's fence is not larger than every earlier one, or
  `AcquireLock` reports a fence the store did not apply for it (P2);
- the fences of applied fenced writes decrease (P3);
- `AcquireLock` returns later than its deadline plus `rpc_timeout` (P8).

The network delays, loses, duplicates and applies late any request, and
reports `Unknown` for applied writes. Runs use `testing/synctest`: seeded,
with simulated time, but not deterministic in goroutine scheduling. Run over
many seeds, the workload is a test (S). It is written so that a proof that
it never fails would be a meaningful theorem, the Holt-style statement; that
proof is not part of this plan.

## 7. Upstream problems this fork addresses

These come from reading upstream v5 (`d230087`). Those marked
**confirmed** are reproduced by `upstream_test.go`, which runs a copy of
upstream's code (`internal/upstream`) through its public API against the
simulated store with exact clocks; each test passes while upstream shows
the problem, and has a control (the same faults without the problematic
option) or a counterpart on the fork (`TestUpstreamScenariosOnFork`) that
does not.

- **Confirmed:** U1 (`TestUpstreamU1NoMargin`: an action 100 ms after the
  holder's last valid check lands 44 ms after the takeover), U2
  (`TestUpstreamU2RetryDatesLease`), U4 (`TestUpstreamU4MatchOwnerOnly`),
  U8 (`TestUpstreamU8StaleReleaseStopsHeartbeats`), U9
  (`TestUpstreamU9IsExpiredBlocksOnHeartbeat`), and upstream issue #280
  (`TestUpstreamIssue280SpuriousLoss`: closed upstream, still present).
- **Confirmed, upstream #446** (`TestUpstreamIssue446NeverFires`, real time,
  about 3 s): with a safe time equal to the lease, as in the issue, the
  session monitor's callback never runs for a holder cut off from the store.
  Upstream fires `safeTime` after the last successful heartbeat, which is
  not before the lease ends. With a smaller safe time the callback can be
  late or missing, because the monitor waits on the Lock's semaphore that
  the in-flight heartbeat holds (U9); not asserted, racy. It cannot run
  under synctest: that wait is a plain mutex, so the bubble never idles.
- **Fork, #446** (`TestIssue446SessionMonitorFiresUnderPartition`,
  `TestIssue446SessionMonitorQuiet`): a holder cut off (`Cut` or `Kill`)
  gets the callback once, `HoldWindow - safeTime` after acquiring and before
  `IsExpired` turns true; no call for a healthy, released or closed
  session. The fork's `safeTime` is the time left in the hold window, not
  the time since the last heartbeat.
- **Fork, #560 and #15** (`TestIssueGoroutinesExitWhenSessionEnds`): the
  session goroutine and the monitor goroutine exit when the session is
  released, the client closed, the lease expires with a heartbeat
  unresolved, or another client takes over; checked by goroutine count
  inside the bubble. Removing the monitor's `<-l.done` case makes it fail.
- **P10 fuzzing** (`FuzzDecode`, `store_fuzz_test.go`): `decode` returns a
  `*DecodeError` or a valid item (fields in range, fence <= version, no
  reserved attribute in `extra`), and `decode(encode(x)) == x`. A 120 s run
  (9.2 M executions) found nothing.
- **P10 and P2, P3, P8 fuzzing through the driver**
  (`FuzzDriverNetwork`, `FuzzDriverStore`, `driver_fuzz_test.go`): two real
  clients, driven through the public API, against the simulated store with
  the fuzz input choosing, per request, what the client sees (success,
  throttling, 5xx, timeouts, fatal errors, writes applied late or twice or
  with the answer lost, a ConditionalCheckFailed with the real item, an
  older real item, or no item). `FuzzDriverStore` also returns malformed
  items to reads and to ConditionalCheckFailed, and can start with a
  malformed item in the table. Oracles: P1, P2, P3, P8, `IsExpired` after a
  session ends, the retry budget, and P10 (a malformed item delivered to an
  `AcquireLock` or `Get` makes it return a `*DecodeError`; nothing acquires
  over a malformed item). 5 min each, 8 workers: 3.08 M and 3.22 M
  executions, no finding (`docs/simulation.md`, "Fuzzing the driver"). A
  later rerun found one: at its deadline a waiter whose reads are answered
  instantly re-read in a loop until the millisecond clock moved. The driver
  now waits a millisecond before a wake that is already due; the seed is
  kept.
- The Veil model's runs 4, 7 and 9 are U1, U2 and U4 as protocol
  counterexamples (`docs/veil-model.md`).

- **U1. No clock or pause margin.** `isExpired` is `time.Since(lookupTime) >
  leaseDuration`, and a waiter takes over after the same duration from its
  read. Any clock-rate error or check-to-action delay lets two clients act at
  once. The session monitor's `safeTime` leaves the margin to the user.
- **U2. Heartbeat retry dates the lease from the retry.** With
  `HeartbeatRetries`, a heartbeat that landed but returned an error is
  retried: the retry reads the new RVN, writes it again unchanged
  (`currentRVN = targetRVN`), and sets `lookupTime` to the retry's send time.
  A waiter that read the new RVN in between sees no change and expires the
  lease from its earlier read, while the holder's `IsExpired()` stays false
  for longer.
- **U3. Delete on release resets the version.** Harmless upstream (it has no
  fence), fatal to a fencing token.
- **U4. `UnsafeMatchOwnerOnly`.** A heartbeat conditioned on the owner name
  alone renews a record written by another session of the same owner name.
- **U5. A missing `leaseDuration` reads as zero.** `createLockItem` parses an
  empty string as a zero lease, so a waiter may take such an item at once.
- **U6. Ambiguous acquisition outcomes.** An SDK retry of an acquiring
  `PutItem` whose first attempt landed fails its condition; upstream returns
  "not granted" and, on the next attempt, waits out a lease on its own item.
  Liveness only.
- **U7. No fencing token.** The random RVN gives no order between sessions.
- **U8. Releasing a stale `Lock` stops the current session's heartbeats.**
  The client keeps one heartbeat entry per key, and `ReleaseLock` deletes the
  key's entry whichever `Lock` it is given. Releasing an old `Lock` for a key
  the client has since re-acquired silently stops renewing the new one, whose
  lease then lapses. (Upstream's `TestClientBasicFlow` relied on this to let
  a second client in.) The fork keeps sessions apart.
- **U9. `IsExpired` blocks behind an in-flight heartbeat.** The Lock's
  semaphore is held across the heartbeat's DynamoDB request, so the check a
  holder makes before acting waits for DynamoDB, up to the heartbeat's
  timeout (the heartbeat period). The fork's `IsExpired` reads the core's
  state under a lock held only for the step, never across I/O.
- **Issue #280. A heartbeat that landed but whose answer was lost loses the
  lock.** Without `HeartbeatRetries`, the client keeps the old RVN, its next
  heartbeat fails its condition, and it reports the lock lost while the
  item names it (spec P5); nobody can take it for a lease. Upstream closed
  the issue by adding the retry that U2 is about. The fork resolves the
  outcome by reading the item's writer nonce (3.4).

## 8. Trusted base

The proofs do not cover, and the system trusts:

- DynamoDB implementing the semantics in 1.3, the AWS SDK, HTTP and TLS.
- The Go runtime, the OS clock (A1) and `crypto/rand` (A9, A10).
- The driver: the exported `Client`, which reads the clock, draws nonces,
  applies timeouts, sends requests and maps their results to core events.
  It is covered by S and T, not proofs. Every decision is in the core. Two
  of its mappings are proved: `core.ReadEvent` and `core.CasEvent` turn the
  outcome of a request (found, absent, failed; applied, condition failed
  with or without an item, other error) into the event, and `core.RecordValid`
  checks every decoded item (version at least 1, fence at most version,
  numbers at most 2^63-1). What stays trusted is the code around them in
  `store.go`: that it reports the right outcome code and decoded record
  (reading the SDK's result), `strconv` parsing, and that `encode` then
  `decode` returns the record written (`FuzzDecode`, S).
- Goose's translation of Go to Lean and Perennial's semantics of it, Lean's
  kernel, and Veil, including its model checker, whose results are not
  kernel-checked.
- The hypotheses of the refinement: that DynamoDB's conditional `PutItem`
  and consistent `GetItem` behave as in 1.3 (the premises of
  `E_readEvent` and `E_casEvent`, which prove the driver's events match the
  store's reply from them), that the core's clock is the model's time, and
  fresh nonces, tested by S.
- The link between the Go core's Lean model (Lean 4.36, Perennial) and the
  copy the refinement uses (Lean 4.35, Veil): `scripts/check-model-copy.py`
  checks the copy is the same text over structures with Goose's field
  lists; Lean does not (`docs/refinement.md`).
