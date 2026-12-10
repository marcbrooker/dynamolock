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

## Limits

- Model checking is exhaustive only within the instance's bounds.
  lease-client proves P1-P5 for every size by inductive invariants; those
  proofs are for its model, which differs from this one by the shared-owner
  generalisation, and are not repeated here.
- The link from the Go core to this model is not yet proved. The core is
  proved equal, function by function, to its Lean model
  (`verification/goose`), and tested identical to lease-client's Rust core,
  which lease-client proves refines its Veil model; a refinement proof from
  `DynamoLock.M.step` to this model's transitions is the remaining step.
