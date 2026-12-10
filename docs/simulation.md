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
