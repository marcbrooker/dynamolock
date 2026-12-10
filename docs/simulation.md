# The self-checking workload

`sim_test.go` is the fork's end-to-end correctness statement, written as a
program in the style of Holt's self-checking workloads
([arXiv:2612.15270](https://arxiv.org/abs/2612.15270)): it drives real
`Client`s through the public API against a simulated DynamoDB and fails if
the run breaks a property of `docs/spec.md`. It runs under
`testing/synctest`, so two simulated minutes per run cost milliseconds.

```sh
go test -run TestSelfCheckingWorkload .              # 200 seeds (20 with -short)
SIM_SEEDS=2000 go test -run 'TestSelfCheckingWorkload$' .
SIM_SEED=17 go test -run 'TestSelfCheckingWorkload$' -v .
```

## The world

- **Store** (`internal/sim`): linearizable; each request is applied at one
  instant. It understands exactly the requests the client sends (GetItem,
  the two conditional PutItems, the fenced TransactWriteItems).
- **Network**, per request: latency up to 20 ms each way; 5% delayed by up
  to 2 s more (past the 100 ms RPC timeout, so the write lands after the
  client gave up); 5% lost; 5% applied with the answer lost; 5% applied
  twice, the client seeing the second answer (an SDK retry, which fails its
  condition against the first).
- **Partitions**: while holding, a client's path is cut now and then for up
  to two leases. The client keeps running and keeps judging its lease by its
  own clock: this is the case timing-based exclusion exists for.
- **Crashes**: each client slot crashes at a random time (its path dies;
  the process stops) and is replaced by a new client with a new owner id.
- **Clocks**: each client's clock runs at a fixed rate within ±5% of real
  time; the clients are configured with that bound (`WithMaxClockRateError`).

Three client slots share one lock with a 3 s lease, 1 s heartbeat and a
100 ms pause bound. Each acquires (sometimes with `FailIfLocked`), then
repeatedly checks `IsExpired` and, if it is false, acts up to 100 ms later;
issues fenced writes; and releases, or not.

## The checks

| Property | Check |
|---|---|
| P1 | every action a session took because `IsExpired` was false landed before the store applied any later session's acquisition |
| P2 | each acquisition the store applies has a fence above every earlier one; every fence `AcquireLock` reports is one the store applied for that client |
| P3 | the fences of applied fenced writes never decrease |
| P8 | `AcquireLock` returns within its deadline plus one RPC timeout, in the client's time |
| A5 | every read is consistent |

Over 500 seeds: 8,014 acquisitions, 159,277 actions and 27,677 applied
fenced writes, with no violation.

## Can it fail?

`TestSelfCheckingWorkloadCatchesBrokenAssumptions` breaks one assumption at
a time and requires some run to break P1, and no run to break anything else:

- clocks drifting 10% while the clients are configured for 0 ppm (A1);
- actions landing up to 2 s after their check, with a 100 ms bound (A3).

Both find P1 violations within the first 20 seeds. Before partitions were
added, neither did: without a client that keeps acting while its heartbeats
fail, nothing ever takes over from a live holder.

## Limits

- Goroutine scheduling under `synctest` is not deterministic. A seed fixes
  the faults and choices, not always the interleaving, so a failing seed may
  need several reruns to reproduce.
- The store is not DynamoDB: it is the model of 1.3, and DynamoDB Local
  tests (`fork_test.go`) check the client against the real request formats.
- P5 (no spurious loss) is not checked: it needs the client's tracked
  nonces, which the workload does not see. The Veil model checks it.
- This is a test over many runs, not a proof over all of them. A Holt-style
  proof that the workload never fails would need the Go runtime, the client
  and the store in Perennial's semantics, with clocks; that is not part of
  this fork.

# Model monitor

The workload checks properties of a run. The model monitor checks that the
run is a run of the Veil protocol model (`docs/veil-model.md`): it replays
each simulation run of the real driver and core, step by step, through the
model's own transitions, and fails on any step the model refuses. This tests
the hypotheses a refinement of the core to the model rests on, on the real
driver code: the events the core sees are what the store did, the core's
clock is the model's time, and nonces are fresh.

## What it checks

The oracle (`verification/monitor/Oracle.lean`) is the model's executable
extraction, the code `#model_check compiled` runs, as a program that
executes a list of action labels on a model state and prints the state.
`monitor_test.go` keeps one model state for a whole run, with one model
client per client slot (three), and drives it through the run's trace:

| Run event | Model actions |
|---|---|
| core step: Idle, Acquire | `startAcquire` |
| Reading, ReadDone | `recvAcquireRead`, then optionally `sendAcquire` or `giveUp` |
| Reading or Resolving, ReadFailed | `retryRead` or `giveUp` |
| Waiting, Wake | `sendAcquire`, `giveUp`, `poll` or none |
| Writing, CasOk or CasConflict | `recvAcquire`, then optionally `sendAcquire` or `giveUp` |
| Writing, CasUnknown | `acquireTimeout` or `giveUp` |
| Resolving, ReadDone | `recvAcquireResolve`, then optionally `sendAcquire` or `giveUp` |
| Holding, Renew or Release | `sendHeartbeat` or `sendRelease` (or none) |
| Renewing, CasOk or CasConflict | `recvHeartbeat`, then optionally `sendRelease` |
| Renewing, CasUnknown | `heartbeatTimeout` or `crash` (the lease ran out) |
| RenewResolving, ReadDone | `recvHeartbeatResolve`, then optionally `sendRelease` |
| RenewResolving, ReadFailed | `retryRead` or `crash` |
| Releasing, any answer | `finishRelease` |
| store executes a GetItem whose answer the client received | `storeRead` |
| store executes a PutItem for the request in flight | `storeApply` |
| store executes a PutItem the client timed out on | `applyZombie` |
| store executes a request a second time (Duplicate fault) | `sdkRetry` |
| store applies a fenced write | `fencedWrite` |
| a client is killed | `crash` |
| simulated time passes | `tick`, one per millisecond |

Around each core step the monitor requires that: before it, the core state
and the slot's model fields are related (`rCheck`: same phase, version,
fence, lease start, observation, pending write, request and read slots, with
nonces renamed to the model's numbering and the clock offset added) and the
event is what the model's response slot holds (`eCheck`); after it, the
relation holds again and the model sent what the core's command asks for,
at the step's time (`cmdCheck`). The model must have a candidate action
sequence that gets from one to the other. When a store event runs, the
model's lock record must equal the store's, before and after. After every
event the relation is rechecked for all slots, and the model's own ghost
flags (P2 `fenceDecreased`, P3 `resBad`, P5 `lostWrongly`) and P1 over its
`valid` predicate are read.

The relations are written for this monitor from the correspondence above.
They are not the definitions of a machine-checked refinement proof (there
is none yet), so a mistake in them shows as a divergence on correct code,
not as a hidden failure.

## Exact clocks

The model has one real time. Monitored runs therefore use clocks that equal
real time: no drift, no pause between an `IsExpired` check and its action
(`monitorParams`), and each client's clock origin is a whole millisecond
after the run's start, so a client's `now` differs from model time by a
constant that the monitor checks at every step. `holdMax` is the client's
hold window and `waitMin` its lease, both in milliseconds. Monitored runs
differ from the workload's in two more ways, both because the model has one
session per client and one owner id per client: a slot keeps its owner id
(slot + 1) when its client is replaced after a crash, and a client that
still holds a lock it did not release stops (is killed) instead of starting
another session beside it.

## Build and run

```sh
scripts/build-veil-oracle.sh                       # about 5 minutes; 30 s to relink
DYNAMOLOCK_MONITOR=1 go test -run TestModelMonitor -v .             # 200 seeds
DYNAMOLOCK_MONITOR=1 SIM_SEEDS=500 go test -run TestModelMonitor -v .
DYNAMOLOCK_MONITOR=1 SIM_SEED=17 go test -run TestModelMonitor -v .
```

The script builds `target/veil-oracle/ModelCheckerMain` in its own copy of
the Veil workspace (`target/veil-monitor`), from `Protocol.lean` up to
`#gen_spec`, then `#gen_executable`, and smoke-tests one acquisition. The
test skips without `DYNAMOLOCK_MONITOR` or without the binary
(`DYNAMOLOCK_VEIL_ORACLE` names another path). The driver has one hook for
it, an unexported `Client.stepTrace` called from `Lock.stepWith` (a nil
check per step when unused); the store has a `Trace` callback.

## Results

500 seeds (`SIM_SEEDS=500`, 31 s on 64 cores), two simulated minutes each,
three clients, the faults of the workload:

- 473 runs replayed to the end; 27 stopped outside the model (5.4%); 0
  diverged.
- 750,674 of 770,979 trace events replayed (97.4%), including 379,813 core
  steps, each matched to a model action sequence (none ambiguous), 61.5
  million model ticks, 42,530 `storeApply`, 1,632 `applyZombie`, 1,892
  `sdkRetry` and 37,361 applied fenced writes, 29 of them after their
  session had ended.
- Skipped without a model action: 19,161 GetItem executions whose answer the
  client never saw, 305 writes that landed after the model had forgotten
  them and failed their condition, 7,914 steps of killed clients.
- The model's own properties: no P1, P2, P3 or P5 violation in any replay.

Every outside-the-model stop is the same: **a write that timed out landed
after a newer write of the same client had timed out too**. The model keeps
one such "zombie" write per client and a newer timeout replaces the older
one, so the older write's landing is an environment behaviour the model does
not have. The real client can have two: the replay stops there, and the
events after it are not checked. About one run in twenty reaches this.

### A mutant the property checks miss

Dating a new lease from the answer instead of from the send (in
`internal/core/core.go`, `stepWriting` on `EvCasOk`: `s.Cur.At` replaced by
`now`; not committed) is the model's `stampAtSend := false` (Veil check 5).
With it:

- `TestSelfCheckingWorkload` over 500 seeds passes: the workload does not
  make an acquisition's answer slow enough, at the margin, for P1 to fail.
- `TestModelMonitor` over 500 seeds fails every seed, at the first
  acquisition, with `R after: lease start: core 32 (model time 32), model
  17`: the model started the lease when the request was sent.

The monitor sees the mistake at the step where it is made. The property
checks need a run where the late stamp lets two holders overlap.

## Limits

- The monitor shows that these runs are runs of the model. It does not
  show that every run is: the seeds cover the workload's faults, not every
  interleaving, and goroutine scheduling under `synctest` is not
  deterministic.
- A run stops at the first event outside the model (5.4% of runs) and the
  rest of that run is unchecked.
- The model has three clients, one key, one session per client, one owner
  id per client, and times and versions as the model's bounded naturals; the
  monitored runs avoid what it cannot express (sessions alongside each
  other, a new owner id after a crash) instead of testing it.
- Time is whole milliseconds. Several events in one millisecond are checked
  in the order the trace recorded them, which is a legal order, not the
  only one.
- A divergence is a bug in the core, the driver, the simulated store, the
  oracle, or the monitor's relations. The first three are what the test is
  for; telling them from the last two takes reading the step.
- The one mutant above shows the monitor catches a lease-start error. It was
  not run against every design flag of the model.
