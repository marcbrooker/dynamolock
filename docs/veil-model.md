# The Veil protocol model

`verification/veil/DynamoLock/Protocol.lean` models the fork's protocol
(`docs/spec.md` section 3) in [Veil](https://github.com/verse-lab/veil):
sessions, a linearizable store, real time, timeouts whose writes land later
(zombies), SDK retries, crashes and fenced writes. It is lease-client's
model, adapted in two ways:

- **Shared owner ids.** With `shareOwner`, both model sessions belong to one
  client: the store's owner field no longer tells them apart, so a session
  can recognise its own writes only by nonce and fence. This is the case the
  fork allows (concurrent `AcquireLock` calls for one key) and lease-client
  forbids.
- **DynamoDB fenced writes only.** Fenced writes are atomic with the lock
  check, as `TransactWriteItems` is; lease-client's DSQL write-skew variant
  is gone.

The header comment lists what is modelled and each design flag.

## Results

`scripts/check-veil.sh` builds the model and checks every result against
its `-- expect:` comment. Instance: 2 sessions, real time up to 3, versions
up to 2 (3 where noted), `holdMax 1 < waitMin 2`.

| Run | Configuration | Result |
|---|---|---|
| 1 | correct protocol, separate clients, every fault on | no violation, 10,198,126 states |
| 2 | correct protocol, one client's two sessions, every fault on | no violation, 10,046,746 states |
| 3 | witness: a second session acquires | violates `witness_no_second_session` (reachable) |
| 4 | **U1**: `holdMax = waitMin` (no margin) | violates `mutual_exclusion` |
| 5 | lease from the response, not the send | violates `mutual_exclusion` |
| 6 | waiter's timer from the read's send | violates `mutual_exclusion` |
| 7 | **U2**: after an ambiguous outcome, lease from the latest request | violates `mutual_exclusion` |
| 8 | SDK retries, conflict not checked against the writer nonce | violates `no_spurious_loss` |
| 9 | **U4**: shared owner, holder matches by owner alone (versions 3) | violates `owner_only` |
| 10 | no timing at all (`waitMin 0`), P1 off, shared owner: fencing alone | no violation, 16,959,636 states |
| 11 | correct protocol, shared owner, versions 3 (run 9's counterpart) | no violation |

Runs 4, 7 and 9 are upstream dynamolock's choices (`docs/spec.md` section
7). Run 9's counterexample: session 0 acquires; session 1 waits out the
lease and steals; session 0's heartbeat conflicts with session 1's record,
which names the same owner; matching by owner alone, session 0 takes it for
one of its own writes, keeps the lock at session 1's version, and sends a
release that would apply to session 1's lock with session 0's older fence.

The full gate takes about 10 minutes on 64 cores, with a peak of 19 GiB.

## Re-checking

Needs the Veil workspace the Unveil skill installs
(`~/.cache/unveil/skill/7277d7f05700-<arch>-<os>`, Lean 4.35.0) and its
`veil_build.py`; the script copies the workspace to `target/veil` once.

```sh
scripts/check-veil.sh          # all 11 runs; VEIL_MEM_GIB caps memory
```

The gate fails on an unexpected violation, a mutation that no longer
fails, a violation of the wrong property, or a missing or extra result.

## Fencing at every size

P2 (`fence_monotonic`: the store's fence never goes down), P3
(`fenced_ordered`: fenced writes commit in non-decreasing fence order) and
P4 (`owner_only`: a heartbeat or release write, in flight or delayed, that
the store would apply is by the session the store names, at the store's
fence) hold in every reachable state of the Veil model, for any number of
sessions and with no bound on time, versions or nonces
(`DynamoLockRefinement.reachable_fencing` and `reachable_owner_only` in
`verification/refinement/DynamoLockRefinement/Invariants.lean`). With the
refinement's run theorem they hold in every model state along every run of
the Go core (`run_fencing`, `run_owner_only`, `docs/refinement.md`).

The proof is an inductive invariant. `scripts/veil_spec.py` derives the
module `Models.DynamoLock.Spec` from `Protocol.lean`: the model's text up to
`#gen_spec`, without the model checks and the `state_constraint`s (which
prune the model checker's search and are not part of the transition
system), and with 48 invariant clauses added. With P2, P3 and P4 they hold
initially and are preserved by each of the model's 22 actions. The clauses
are ported from lease-client's 22, with these changes:

- **Shared owner ids.** With `shareOwner` the store's owner field no longer
  identifies a session, so lease-client's clauses that equate "the response
  names me" with "the store's owner is me" become "the response names me
  iff `shareOwner` or the store's owner is me". A session's heartbeat or
  release can then only be shown to be its own through the fence and the
  nonce. New clauses say that a fence names one session (while the store's
  fence is the one a holder, a successful response, or a recognised
  conflict or read carries, the store's owner is that session) and that
  nonces are unique (every live nonce is below the counter, the live nonces
  of different sessions differ, and a record written by a nonce a session
  tracks names that session).
- **`checkFence`.** The holder's conflict and resolve checks compare the
  record's fence with the session's only when `checkFence` is on. The proof
  makes it the module's one `assumption` (`check_fence`). Without it, the
  model check of run 9 shows P4 fails, and the invariant is no longer
  inductive: with the assumption removed (and cvc5's answers trusted, for
  speed), 6 of 1,196 verification conditions fail, all in `recvHeartbeat`
  and `recvHeartbeatResolve` (the holder's view of its record:
  `holder_view`, `holder_record_owner`, `fence_le_myver`).
- **`fencedWrite`.** DynamoDB's fenced write is one atomic action, so
  lease-client's clause about open fenced snapshots and its `fencedLocksRow`
  assumption are gone.

Every other theory constant is left free: `shareOwner`, `sdkRetries`,
`fencing`, the other design flags (`stampAtSend`, `waitFromReceive`,
`resolveByWriter`, `checkWriterOnConflict`), `holdMax`, `waitMin` and the
bounds `maxTime`, `maxVer`, `maxNonce`. So P2, P3 and P4 hold whichever way
those are set, timing assumptions included. The result keeps the model's
shape: one outstanding request and one read per session, one timed-out write
that may still land, and one earlier `Unknown` write the session tracks.

There are 1,196 verification conditions: for the initial state and for each
of the 22 actions, one per clause (48 invariant clauses and the three
properties) and one that the action does not fail. Veil proves each with cvc5 and
reconstructs the proof as a Lean term (`veil.smt.trust false`), so the
Lean kernel checks them. `reachable_inv` assembles the generated theorems
by induction over the transition system Veil assembles
(`relationalTransitionSystem`, the one the refinement's run theorems use).
The axiom audit (`DynamoLockRefinement/Audit.lean`) shows `propext`,
`Classical.choice` and `Quot.sound` only, and no `sorry`.

```sh
python3.12 scripts/check-veil-invariants.py --keep   # the invariant alone: ~19 min, 19.5 GiB peak
scripts/check-refinement.sh                         # the Lean proofs that use it, and the axiom audit
```

`check-veil-invariants.py` fails if any verification condition fails, if a
proof was not reconstructed, or if a proof uses `sorry`. `--keep` keeps the
build products, which `check-refinement.sh` imports (otherwise it rebuilds
them).

## What is proved with an SMT solver

Every verification condition of the fencing invariant above is
reconstructed and kernel-checked; nothing there trusts cvc5's answers.

**P1 (mutual exclusion) and P5 (no spurious loss) at every size, cvc5
trusted.** `python3.12 scripts/check-veil-invariants.py --p1` builds
`Models.DynamoLock.P1`: the same module with lease-client's P1 and P5
clauses added (`INVARIANTS_P1` in `scripts/veil_spec.py`, 84 clauses beyond
the 48 above, 132 in all). cvc5 proves all 3,128 verification conditions
(2,357 s, 31.5 GiB peak, on 2026-12-11), with its answers trusted rather
than reconstructed. So in every reachable state, for any number of
sessions, at most one session holds a lease it judges valid, and no session
concludes it lost a lock held by a write it can know is its own.

The clauses are lease-client's with one change: a response's or a read's
`Mine` is `shareOwner ∨ sOwner = C`, as in the fencing invariant
(`read_view`, `conflict_view`). The clauses that name `sOwner = C` as "the
record is C's" carry over unchanged, because the model's `sOwner` is still
the model session that wrote the record when sessions share an owner id; no
session reads it except through `Mine`. Clauses of the same name as one of
the 48 above are dropped (`p1_clauses` checks the texts agree). As there,
P1's clauses are guarded by the four settings the Go core uses
(`holdMax < waitMin`, leases from send times, waiting from read responses,
resolving by writer) and P5's by `checkWriterOnConflict`, so P2 to P4 still
hold for every setting.

This is not yet a Lean theorem. lease-client turns the same clauses into one
by a hand proof in Lean (`LockRefinement/P1/` there; cvc5's proofs could not
be reconstructed in reasonable time). Porting that proof is the next step;
until then the run theorems cover P2 to P4 only, and P1 and P5 rest on
cvc5.

## Limits

- Model checking is exhaustive only within the instance's bounds. P2, P3
  and P4 are also proved at every size, kernel-checked (above); P1 and P5
  are proved at every size with cvc5's answers trusted.
- The Go core's Lean model (`DynamoLock.M.step`) is proved to refine this
  model's session (`docs/refinement.md`), through a textual copy of the Go
  model that a script, not Lean, checks against the original.
