#!/usr/bin/env python3
"""Derives Models/DynamoLock/Spec.lean, the Veil module the refinement proof
imports, from verification/veil/DynamoLock/Protocol.lean, and with it the
inductive invariant that proves P2, P3 and P4 at every size.

The module is Protocol.lean up to and including `#gen_spec`, so its state,
actions and transition system are exactly the model's: the same text,
elaborated by the same Veil. These changes leave the transition system
alone:

- the trace queries and `#model_check` runs after `#gen_spec` are dropped,
  so importing the module runs no search;
- the `state_constraint`s are dropped. They prune the model checker's
  search and are not part of the transition system (its `assumptions` are
  only the module's `assumption`s);
- the safety properties other than P2 (`fence_monotonic`), P3
  (`fenced_ordered`) and P4 (`owner_only`) are dropped: they are not
  proved by induction.

And these add the proof:

- one assumption, `checkFence`: a holder recognises its own writes by owner
  and fence, the correct protocol's design flag (the `checkFence := false`
  model check, upstream's U4, violates `owner_only`). The other design flags
  and `shareOwner`, `sdkRetries`, `fencing`, the time and version bounds are
  left free: P2, P3 and P4 are proved for every setting of them;
- the invariant clauses in INVARIANTS;
- `#check_invariants`, which proves that the clauses, with P2, P3 and P4, hold
  initially and are preserved by every action, and `#gen_theorems`, which
  adds each proved verification condition as a Lean theorem;
- `veil.smt.trust false`: cvc5's answers are reconstructed as Lean proofs,
  so the theorems are checked by the Lean kernel and depend on no axiom
  beyond Lean's standard three.

  python3 scripts/veil_spec.py Protocol.lean Spec.lean   # writes Spec.lean if it changed
  python3 scripts/veil_spec.py Protocol.lean -           # prints it
"""

import re
import sys
from pathlib import Path

ASSUMPTIONS = """
-- A holder recognises its own writes by owner and fence (the correct
-- protocol; upstream's UnsafeMatchOwnerOnly is `checkFence := false`).
assumption [check_fence] checkFence
"""

# Versions only grow, so "while the store is still at version v, its fence
# is f" is inductive without any history: every request, response and view
# that carries a version and a fence says so, and carries a version no newer
# than the store's.
#
# Owners. Without `shareOwner` the store's owner field tells sessions apart,
# and a response says `Mine` exactly when the store's owner is the session.
# With it, `Mine` is always true, and a session knows a record is its own
# only from a nonce it tracks (the writer's nonce is unique to its request) or
# from its fence (a fence names one acquisition, so one session).
INVARIANTS = """
-- Fences are versions of acquisitions, so the store's fence is at most its
-- version.
invariant [fence_le_version] sFence ≤ sVer

-- An acquisition write creates fence = version = expected + 1.
invariant [acquire_request] rq C ≠ empty ∧ rqKind C = acq → rqFence C = rqExpect C + 1
invariant [acquire_zombie] zb C ∧ zbKind C = acq → zbFence C = zbExpect C + 1

-- A heartbeat or release write keeps the fence of the record it expects.
invariant [session_request]
  rq C ≠ empty ∧ rqKind C ≠ acq → rqExpect C ≤ sVer ∧ (sVer = rqExpect C → sFence = rqFence C)
invariant [session_zombie]
  zb C ∧ zbKind C ≠ acq → zbExpect C ≤ sVer ∧ (sVer = zbExpect C → sFence = zbFence C)

-- Which requests each phase can have outstanding.
invariant [holds_iff_holding] holds C ↔ phase C = holding
invariant [no_request_unless_writing]
  phase C = idle ∨ phase C = reading ∨ phase C = waiting → rq C = empty
invariant [acquiring_request] phase C = acquiring ∧ rq C ≠ empty → rqKind C = acq
invariant [holding_request]
  phase C = holding ∧ rq C ≠ empty →
    rqKind C = hb ∧ rqFence C = myFence C ∧ rqExpect C = myVer C
invariant [releasing_request] phase C = releasing ∧ rq C ≠ empty → rqKind C = rel

-- What a holder believes about the record was true when it learned it.
invariant [holder_view] holds C → myVer C ≤ sVer ∧ (sVer = myVer C → sFence = myFence C)

-- Responses describe a record the store had.
invariant [applied_response]
  rq C = answered ∧ rsOk C → rqExpect C + 1 ≤ sVer ∧ (sVer = rqExpect C + 1 → sFence = rqFence C)
invariant [conflict_response]
  rq C = answered ∧ ¬ rsOk C → rsVer C ≤ sVer ∧ (sVer = rsVer C → sFence = rsFence C)
invariant [read_response] rd C = answered → rdVer C ≤ sVer ∧ (sVer = rdVer C → sFence = rdFence C)

-- Fenced writes commit at the store's current fence, which never falls.
invariant [resource_fence] resFence ≤ sFence

-- P4: the same facts about the store's owner. While the store is still at
-- the version a session write expects, or a holder or a response describes,
-- it names the session that has it.
invariant [session_request_owner]
  rq C ≠ empty ∧ rqKind C ≠ acq ∧ sVer = rqExpect C → sOwner = C
invariant [session_zombie_owner] zb C ∧ zbKind C ≠ acq ∧ sVer = zbExpect C → sOwner = C
invariant [holder_record_owner] holds C ∧ sVer = myVer C → sOwner = C
invariant [applied_owner] rq C = answered ∧ rsOk C ∧ sVer = rqExpect C + 1 → sOwner = C
invariant [conflict_owner]
  rq C = answered ∧ ¬ rsOk C ∧ sVer = rsVer C → (rsMine C ↔ (shareOwner ∨ sOwner = C))
invariant [read_owner]
  rd C = answered ∧ sVer = rdVer C → (rdMine C ↔ (shareOwner ∨ sOwner = C))

-- Nonces: every live nonce is below the counter, so a fresh one is new, and
-- the live requests of different sessions have different nonces.
invariant [writer_lt_ctr] sWriter < nonceCtr
invariant [rq_lt_ctr] rqNonce C < nonceCtr
invariant [zb_lt_ctr] zb C → zbNonce C < nonceCtr
invariant [pend_lt_ctr] pendValid C → pendNonce C < nonceCtr
invariant [pend_nonce_pos] pendValid C → pendNonce C ≠ 0
invariant [zb_nonce_pos] zb C → zbNonce C ≠ 0
invariant [rq_nonce_pos] rq C ≠ empty → rqNonce C ≠ 0
invariant [rq_nonce_distinct] C ≠ D ∧ rqNonce C ≠ 0 → rqNonce C ≠ rqNonce D
invariant [zb_rq_distinct] zb D ∧ C ≠ D ∧ rqNonce C ≠ 0 → zbNonce D ≠ rqNonce C
invariant [pend_rq_distinct] pendValid D ∧ C ≠ D ∧ rqNonce C ≠ 0 → pendNonce D ≠ rqNonce C
invariant [pend_zb_distinct] pendValid D ∧ zb C ∧ C ≠ D → pendNonce D ≠ zbNonce C
invariant [pend_pend_distinct] pendValid D ∧ pendValid C ∧ C ≠ D → pendNonce D ≠ pendNonce C

-- A record written by a request a session tracks is that session's.
invariant [writer_owner_rq] rqNonce C ≠ 0 ∧ sWriter = rqNonce C → sOwner = C
invariant [writer_owner_pend] pendValid C ∧ sWriter = pendNonce C → sOwner = C

-- What a session reads or is told about the record names the writer.
invariant [read_writer]
  rd C = answered → (sVer = rdVer C → sWriter = rdWriter C)
invariant [conflict_writer]
  rq C = answered ∧ ¬ rsOk C → (sVer = rsVer C → sWriter = rsWriter C)

-- A fence names one acquisition, so one session: while the store's fence is
-- the one a holder, a response or a read carries, the store's owner is the
-- session that learned it, for a record it knew to be its own.
invariant [holder_fence_owner] holds C ∧ sFence = myFence C → sOwner = C
invariant [applied_fence_owner] rq C = answered ∧ rsOk C ∧ sFence = rqFence C → sOwner = C
invariant [conflict_fence_owner]
  rq C = answered ∧ ¬ rsOk C ∧ rsMine C ∧ ¬ rsRel C ∧
    (rsWriter C = rqNonce C ∧ rqNonce C ≠ 0 ∨ pendValid C ∧ rsWriter C = pendNonce C) ∧
    sFence = rsFence C → sOwner = C
invariant [read_fence_owner]
  rd C = answered ∧ rdMine C ∧ ¬ rdRel C ∧
    (rdWriter C = rqNonce C ∧ rqNonce C ≠ 0 ∨ pendValid C ∧ rdWriter C = pendNonce C) ∧
    sFence = rdFence C → sOwner = C

-- Used by the above.
invariant [rq_rd_exclusive] rq C ≠ empty → rd C = empty
invariant [fence_le_myver] holds C → myFence C ≤ myVer C
invariant [rs_fence_le_ver] rq C = answered ∧ ¬ rsOk C → rsFence C ≤ rsVer C
invariant [rd_fence_le_ver] rd C = answered → rdFence C ≤ rdVer C
invariant [rq_fence_le_expect] rq C ≠ empty ∧ rqKind C ≠ acq → rqFence C ≤ rqExpect C
invariant [zb_fence_le_expect] zb C ∧ zbKind C ≠ acq → zbFence C ≤ zbExpect C
-- A timed-out write keeps its nonce until it is resolved.
invariant [resolve_nonce]
  (phase C = acquiring ∨ phase C = holding) ∧ rq C = empty ∧ rd C ≠ empty → rqNonce C ≠ 0
"""

KEEP_SAFETY = {"fence_monotonic", "fenced_ordered", "owner_only"}


def spec_text(src: str) -> str:
    """The Spec module."""
    cut = src.index("#gen_spec")
    out = []
    for line in src[:cut].splitlines():
        m = re.match(r"\s*safety \[(\w+)\]", line)
        if m and m.group(1) not in KEEP_SAFETY:
            continue
        if re.match(r"\s*state_constraint\b", line):
            continue
        if line.startswith("veil module "):
            # Hundreds of clauses make Veil's instance search for the
            # verification conditions slow; without the higher limit it
            # times out and the conditions cannot be translated for cvc5.
            out.append("set_option veil.smt.trust false\n"
                       "set_option veil.smt.timeout 30\n"
                       "set_option synthInstance.maxHeartbeats 1000000\n")
        out.append(line)
    header = ("-- GENERATED by scripts/veil_spec.py from "
              "verification/veil/DynamoLock/Protocol.lean. Do not edit.\n")
    tail = "\n#gen_spec\n\n#check_invariants\n\n#gen_theorems\n\nend DynamoLockProtocol\n"
    return header + "\n".join(out) + "\n" + ASSUMPTIONS + INVARIANTS + tail


def main() -> int:
    args = sys.argv[1:]
    if len(args) != 2:
        print(__doc__, file=sys.stderr)
        return 2
    text = spec_text(Path(args[0]).read_text())
    if args[1] == "-":
        sys.stdout.write(text)
        return 0
    out = Path(args[1])
    if not out.exists() or out.read_text() != text:
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(text)
    return 0


if __name__ == "__main__":
    sys.exit(main())
