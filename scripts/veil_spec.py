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

With --p1 it writes the P1 module instead (INVARIANTS_P1 below).

  python3 scripts/veil_spec.py Protocol.lean Spec.lean   # writes Spec.lean if it changed
  python3 scripts/veil_spec.py Protocol.lean -           # prints it
  python3 scripts/veil_spec.py --p1 Protocol.lean P1.lean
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

# The P1 module (`spec_text(p1=True)`, `veil module DynamoLockP1`) is the
# same model with the P1 and P5 clauses below added, checked with cvc5's
# answers trusted: a quick check while editing them, as in lease-client
# (scripts/veil_spec.py there, whose INVARIANTS_P1 these are, adapted).
#
# Adapted from lease-client's clauses:
# - clauses with the name of one in INVARIANTS are left out (`p1_clauses`
#   checks their text is the same);
# - a response's `Mine` is `shareOwner ∨ sOwner = C`, as in INVARIANTS;
# - no open-snapshot clause: fenced writes are atomic here.
# `sOwner` stays the model session that wrote the record even when sessions
# share an owner id: it is the model's ghost record of the writer, which no
# session reads except through `Mine`.

# The assumptions P1 needs, each a design choice the Go core makes or a fact
# about its configuration: the hold window is shorter than the wait (proved
# of the core's in DynamoLock/Proof/Props.lean), leases date from send times,
# waiters time from read responses, and a resolved write dates the lease from
# its own send time. The P1 clauses are guarded by them rather than made
# module assumptions, so P2, P3 and P4 still hold for every setting.
P1_ASSUMPTIONS = "(holdMax < waitMin ∧ stampAtSend ∧ waitFromReceive ∧ resolveByWriter)"

INVARIANTS_P1 = """
-- Nonces: every live nonce is below the counter, so a fresh one is new, and
-- the live requests of different sessions have different nonces.
invariant [ctr_pos] 1 ≤ nonceCtr
invariant [writer_lt_ctr] sWriter < nonceCtr
invariant [rq_lt_ctr] rqNonce C < nonceCtr
invariant [zb_lt_ctr] zb C → zbNonce C < nonceCtr
invariant [pend_lt_ctr] pendValid C → pendNonce C < nonceCtr
invariant [rq_nonce_pos] rq C ≠ empty → rqNonce C ≠ 0
invariant [pend_nonce_pos] pendValid C → pendNonce C ≠ 0
invariant [zb_nonce_pos] zb C → zbNonce C ≠ 0
invariant [resolve_nonce]
  (phase C = acquiring ∨ phase C = holding) ∧ rq C = empty ∧ rd C ≠ empty → rqNonce C ≠ 0
invariant [inflight_distinct] rq C = inflight ∧ rq D = inflight ∧ C ≠ D → rqNonce C ≠ rqNonce D
invariant [zb_inflight_distinct] zb D ∧ rq C = inflight → zbNonce D ≠ rqNonce C
invariant [rq_nonce_distinct] C ≠ D ∧ rqNonce C ≠ 0 → rqNonce C ≠ rqNonce D
invariant [zb_rq_distinct] zb D ∧ C ≠ D ∧ rqNonce C ≠ 0 → zbNonce D ≠ rqNonce C
invariant [inflight_unapplied] rq C = inflight → sWriter ≠ rqNonce C
-- A session's requests, oldest first: late write, pending write, current request.
invariant [zb_le_rq_nonce] zb C ∧ rqNonce C ≠ 0 → zbNonce C ≤ rqNonce C
invariant [pend_lt_rq] pendValid C ∧ rqNonce C ≠ 0 → pendNonce C < rqNonce C
invariant [zb_rel_older_than_pend] zb C ∧ zbKind C = rel ∧ pendValid C → zbNonce C < pendNonce C

-- Which slots each phase uses. The current request's nonce, kind, expected
-- version and fence stay after a timeout, until the write is resolved.
invariant [rq_rd_exclusive] rq C ≠ empty → rd C = empty
invariant [obs_only_waiting] obsValid C → phase C = waiting ∨ phase C = reading
invariant [idle_quiet] phase C = idle → ¬ pendValid C ∧ rq C = empty ∧ rd C = empty
invariant [no_nonce_idle] phase C = idle ∨ phase C = reading ∨ phase C = waiting → rqNonce C = 0
invariant [holding_req_kept]
  phase C = holding ∧ rqNonce C ≠ 0 → rqKind C = hb ∧ rqFence C = myFence C ∧ rqExpect C = myVer C
invariant [acquiring_req_kept] phase C = acquiring ∧ rqNonce C ≠ 0 → rqKind C = acq ∧ rqFence C = rqExpect C + 1
invariant [releasing_req_kept] phase C = releasing → rq C ≠ empty ∧ rqKind C = rel
invariant [releasing_no_pend] phase C = releasing → ¬ pendValid C

-- What sessions know about the record agrees with it while its version is
-- current; versions and fences are positive for written records.
invariant [obs_view] obsValid C → obsVer C ≤ sVer ∧ (sVer = obsVer C → (sRel ↔ obsRel C))
invariant [read_view]
  rd C = answered →
    (sVer = rdVer C → ((shareOwner ∨ sOwner = C) ↔ rdMine C) ∧ (sRel ↔ rdRel C) ∧ sWriter = rdWriter C)
invariant [conflict_view]
  rq C = answered ∧ ¬ rsOk C →
    (sVer = rsVer C → ((shareOwner ∨ sOwner = C) ↔ rsMine C) ∧ (sRel ↔ rsRel C) ∧ sWriter = rsWriter C)
invariant [applied_view]
  rq C = answered ∧ rsOk C →
    (sVer = rqExpect C + 1 → sOwner = C ∧ sWriter = rqNonce C ∧ (sRel ↔ rqKind C = rel))
invariant [holder_owner] holds C → (sVer = myVer C → sOwner = C ∧ ¬ sRel)
invariant [session_owner] rq C ≠ empty ∧ rqKind C ≠ acq → (sVer = rqExpect C → sOwner = C ∧ ¬ sRel)
invariant [zombie_owner] zb C ∧ zbKind C ≠ acq → (sVer = zbExpect C → sOwner = C ∧ ¬ sRel)
invariant [absent_store] sVer = 0 → sWriter = 0 ∧ sFence = 0 ∧ sRel
invariant [rs_absent] rq C = answered ∧ ¬ rsOk C ∧ rsVer C = 0 → rsWriter C = 0 ∧ rsRel C
invariant [rd_absent] rd C = answered ∧ rdVer C = 0 → rdWriter C = 0 ∧ rdRel C
invariant [store_fence_pos] 1 ≤ sVer → 1 ≤ sFence ∧ sWriter ≠ 0
invariant [rs_fence_pos] rq C = answered ∧ ¬ rsOk C ∧ 1 ≤ rsVer C → 1 ≤ rsFence C ∧ rsWriter C ≠ 0
invariant [rd_fence_pos] rd C = answered ∧ 1 ≤ rdVer C → 1 ≤ rdFence C ∧ rdWriter C ≠ 0
invariant [rs_fence_le_ver] rq C = answered ∧ ¬ rsOk C → rsFence C ≤ rsVer C
invariant [rd_fence_le_ver] rd C = answered → rdFence C ≤ rdVer C
invariant [fence_le_myver] holds C → myFence C ≤ myVer C
invariant [holder_fence_pos] holds C → 1 ≤ myFence C
invariant [rq_fence_le_expect] rq C ≠ empty ∧ rqKind C ≠ acq → rqFence C ≤ rqExpect C
invariant [rq_session_fence_pos] rq C ≠ empty ∧ rqKind C ≠ acq → 1 ≤ rqFence C
invariant [zb_fence_le_expect] zb C ∧ zbKind C ≠ acq → zbFence C ≤ zbExpect C
invariant [zb_session_fence_pos] zb C ∧ zbKind C ≠ acq → 1 ≤ zbFence C

-- Which write produced a record. A record a session's tracked request wrote
-- is the one that request describes, and while it is the store's record no
-- later write of the same session has replaced it.
invariant [store_is_rq]
  sOwner = C ∧ sWriter = rqNonce C ∧ rqNonce C ≠ 0 → sVer = rqExpect C + 1 ∧ sFence = rqFence C
invariant [conflict_own_is_rq]
  rq C = answered ∧ ¬ rsOk C ∧ rsMine C ∧ rsWriter C = rqNonce C →
    rsVer C = rqExpect C + 1 ∧ rsFence C = rqFence C
invariant [read_own_is_rq]
  rd C = answered ∧ rdMine C ∧ rdWriter C = rqNonce C ∧ rqNonce C ≠ 0 →
    rdVer C = rqExpect C + 1 ∧ rdFence C = rqFence C
invariant [zb_same_rq]
  zb C ∧ zbNonce C = rqNonce C → zbKind C = rqKind C ∧ zbExpect C = rqExpect C ∧ zbFence C = rqFence C
invariant [applied_latest]
  rq C = answered ∧ rsOk C ∧ sOwner = C ∧ sFence = rqFence C → sVer = rqExpect C + 1
invariant [conflict_own_latest]
  rq C = answered ∧ ¬ rsOk C ∧ rsMine C ∧ sOwner = C ∧ sFence = rsFence C ∧
    (rsWriter C = rqNonce C ∧ rqNonce C ≠ 0 ∨ pendValid C ∧ rsWriter C = pendNonce C) → sVer = rsVer C
invariant [read_own_latest]
  rd C = answered ∧ rdMine C ∧ sOwner = C ∧ sFence = rdFence C ∧
    (rdWriter C = rqNonce C ∧ rqNonce C ≠ 0 ∨ pendValid C ∧ rdWriter C = pendNonce C) ∧
    ¬ (holds C ∧ rdVer C = myVer C) → sVer = rdVer C
-- A holder's pending write is a heartbeat of its session; if it landed, it
-- produced a version newer than the one the holder knows.
invariant [holder_pend_zb]
  holds C ∧ pendValid C ∧ zb C ∧ zbNonce C = pendNonce C → zbKind C = hb ∧ zbFence C = myFence C
invariant [attempt_pend_zb] ¬ holds C ∧ pendValid C ∧ zb C ∧ zbNonce C = pendNonce C → zbKind C = acq
invariant [holder_pend_store]
  holds C ∧ pendValid C ∧ sOwner = C ∧ sWriter = pendNonce C → sFence = myFence C ∧ myFence C < sVer
invariant [holder_pend_rd]
  holds C ∧ pendValid C ∧ rd C = answered ∧ rdMine C ∧ rdWriter C = pendNonce C →
    rdFence C = myFence C ∧ myFence C < rdVer C
invariant [holder_pend_rs]
  holds C ∧ pendValid C ∧ rq C = answered ∧ ¬ rsOk C ∧ rsMine C ∧ rsWriter C = pendNonce C →
    rsFence C = myFence C ∧ myFence C < rsVer C
invariant [holder_pend_newer_store]
  holds C ∧ pendValid C ∧ sOwner = C ∧ sWriter = pendNonce C → myVer C < sVer
invariant [holder_pend_newer_rd]
  holds C ∧ pendValid C ∧ rd C = answered ∧ rdMine C ∧ rdWriter C = pendNonce C → myVer C < rdVer C
invariant [holder_pend_newer_rs]
  holds C ∧ pendValid C ∧ rq C = answered ∧ ¬ rsOk C ∧ rsMine C ∧ rsWriter C = pendNonce C →
    myVer C < rsVer C

-- What versions requests and late writes expect. A late write expects no
-- newer version than anything its session has seen since; one from an
-- earlier session has an older fence than this attempt's writes.
invariant [acq_expect_le] rq C ≠ empty ∧ rqKind C = acq → rqExpect C ≤ sVer
invariant [zb_acq_expect_le] zb C ∧ zbKind C = acq → zbExpect C ≤ sVer
invariant [zb_expect_le_rq] zb C ∧ rq C ≠ empty → zbExpect C ≤ rqExpect C
invariant [zb_le_obs] zb C ∧ obsValid C → zbExpect C ≤ obsVer C
invariant [zb_le_rd] zb C ∧ rd C = answered → zbExpect C ≤ rdVer C
invariant [zb_le_rs] zb C ∧ rq C = answered ∧ ¬ rsOk C → zbExpect C ≤ rsVer C
invariant [zb_le_my] zb C ∧ holds C → zbExpect C ≤ myVer C
invariant [zb_rel_not_mine] holds C ∧ zb C ∧ zbKind C = rel → zbFence C ≠ myFence C
invariant [zb_rel_lt_rq] zb C ∧ zbKind C = rel ∧ rqNonce C ≠ 0 ∧ rqKind C = acq → zbFence C < rqFence C
invariant [zb_old_lt_rq]
  zb C ∧ zbKind C ≠ acq ∧ (phase C = acquiring ∨ phase C = reading ∨ phase C = waiting) ∧
    rqNonce C ≠ 0 ∧ rqKind C = acq → zbFence C < rqFence C
invariant [zb_old_lt_store]
  zb C ∧ zbKind C ≠ acq ∧ (phase C = acquiring ∨ phase C = reading ∨ phase C = waiting) ∧ sOwner = C ∧
    (sWriter = rqNonce C ∧ rqNonce C ≠ 0 ∨ pendValid C ∧ sWriter = pendNonce C) → zbFence C < sFence
invariant [zb_old_lt_rs]
  zb C ∧ zbKind C ≠ acq ∧ (phase C = acquiring ∨ phase C = reading ∨ phase C = waiting) ∧
    rq C = answered ∧ ¬ rsOk C ∧ rsMine C ∧
    (rsWriter C = rqNonce C ∧ rqNonce C ≠ 0 ∨ pendValid C ∧ rsWriter C = pendNonce C) → zbFence C < rsFence C
invariant [zb_old_lt_rd]
  zb C ∧ zbKind C ≠ acq ∧ (phase C = acquiring ∨ phase C = reading ∨ phase C = waiting) ∧
    rd C = answered ∧ rdMine C ∧
    (rdWriter C = rqNonce C ∧ rqNonce C ≠ 0 ∨ pendValid C ∧ rdWriter C = pendNonce C) → zbFence C < rdFence C

-- Times are in the past.
invariant [stamp_le_now] holds C → stamp C ≤ now
invariant [rqsend_le_now] rqSend C ≤ now
invariant [pendsend_le_now] pendSend C ≤ now
invariant [obstime_le_now] obsTime C ≤ now
invariant [rdsend_le_now] rdSend C ≤ now

-- P1. A holder whose record is no longer the store's is a full wait past its
-- lease start, so at most one lease is valid.
invariant [lease_gone]
  P1OK → holds C ∧ ¬ (sOwner = C ∧ sFence = myFence C ∧ ¬ sRel) → stamp C + waitMin ≤ now
invariant [mutex]
  P1OK → holds C ∧ now ≤ stamp C + holdMax ∧ holds D ∧ now ≤ stamp D + holdMax → C = D

-- A write a session will date a lease from, already replaced in the store,
-- was sent a full wait ago.
invariant [ok_gone]
  P1OK → rq C = answered ∧ rsOk C ∧ rqKind C ≠ rel ∧ ¬ (sOwner = C ∧ sFence = rqFence C ∧ ¬ sRel) →
    rqSend C + waitMin ≤ now
invariant [conflict_own_gone_rq]
  P1OK → rq C = answered ∧ ¬ rsOk C ∧ rsMine C ∧ ¬ rsRel C ∧ rsWriter C = rqNonce C ∧ rqNonce C ≠ 0 ∧
    ¬ (sOwner = C ∧ sFence = rsFence C ∧ ¬ sRel) → rqSend C + waitMin ≤ now
invariant [conflict_own_gone_pend]
  P1OK → rq C = answered ∧ ¬ rsOk C ∧ rsMine C ∧ ¬ rsRel C ∧ pendValid C ∧ rsWriter C = pendNonce C ∧
    ¬ (sOwner = C ∧ sFence = rsFence C ∧ ¬ sRel) → pendSend C + waitMin ≤ now
invariant [read_own_gone_rq]
  P1OK → rd C = answered ∧ rdMine C ∧ ¬ rdRel C ∧ rdWriter C = rqNonce C ∧ rqNonce C ≠ 0 ∧
    ¬ (sOwner = C ∧ sFence = rdFence C ∧ ¬ sRel) → rqSend C + waitMin ≤ now
invariant [read_own_gone_pend]
  P1OK → rd C = answered ∧ rdMine C ∧ ¬ rdRel C ∧ pendValid C ∧ rdWriter C = pendNonce C ∧
    ¬ (sOwner = C ∧ sFence = rdFence C ∧ ¬ sRel) → pendSend C + waitMin ≤ now

-- P5 (no spurious loss), guarded by the one design flag it needs: a session
-- checks the record's writer on a conflict. A session concludes it lost, or
-- did not acquire, only from a response; these say the store has not come
-- to hold a write the session knows since that response was taken.
invariant [spurious_loss] checkWriterOnConflict → ¬ lostWrongly
-- A conflict response shows a record newer than the one the write expected.
invariant [conflict_newer] rq C = answered ∧ ¬ rsOk C → rqExpect C < rsVer C
-- While an acquire's conflict is unread, a store record naming the session
-- and written by a request it tracks is the one the response shows.
invariant [acq_conflict_latest]
  phase C = acquiring ∧ rq C = answered ∧ ¬ rsOk C ∧ sOwner = C ∧ ¬ sRel ∧
    (sWriter = rqNonce C ∧ rqNonce C ≠ 0 ∨ pendValid C ∧ sWriter = pendNonce C) → sVer = rsVer C
-- A holder's session, once a response shows it gone from the store, does
-- not come back.
invariant [hb_conflict_displaced]
  phase C = holding ∧ rq C = answered ∧ ¬ rsOk C ∧ ¬ (rsMine C ∧ rsFence C = myFence C ∧ ¬ rsRel C) →
    ¬ (sOwner = C ∧ sFence = myFence C ∧ ¬ sRel)
invariant [hb_resolve_displaced]
  phase C = holding ∧ rd C = answered ∧ ¬ (rdMine C ∧ rdFence C = myFence C ∧ ¬ rdRel C) →
    ¬ (sOwner = C ∧ sFence = myFence C ∧ ¬ sRel)

-- An acquisition aimed at the current record was sent a full wait after
-- that record was written: after its holder's lease start, or after the send
-- time of the write that produced it, if that write's session tracks it.
invariant [acq_rq_cur]
  P1OK → rq D = inflight ∧ rqKind D = acq ∧ rqExpect D = sVer ∧
    holds C ∧ sOwner = C ∧ sFence = myFence C ∧ ¬ sRel → stamp C + waitMin ≤ rqSend D
invariant [acq_rq_rq]
  P1OK → rq D = inflight ∧ rqKind D = acq ∧ rqExpect D = sVer ∧ ¬ sRel ∧
    sOwner = E ∧ sWriter = rqNonce E ∧ rqNonce E ≠ 0 → rqSend E + waitMin ≤ rqSend D
invariant [acq_rq_pend]
  P1OK → rq D = inflight ∧ rqKind D = acq ∧ rqExpect D = sVer ∧ ¬ sRel ∧
    sOwner = E ∧ pendValid E ∧ sWriter = pendNonce E → pendSend E + waitMin ≤ rqSend D
invariant [acq_zb_cur]
  P1OK → zb D ∧ zbKind D = acq ∧ zbExpect D = sVer ∧
    holds C ∧ sOwner = C ∧ sFence = myFence C ∧ ¬ sRel → stamp C + waitMin ≤ now
invariant [acq_zb_rq]
  P1OK → zb D ∧ zbKind D = acq ∧ zbExpect D = sVer ∧ ¬ sRel ∧
    sOwner = E ∧ sWriter = rqNonce E ∧ rqNonce E ≠ 0 → rqSend E + waitMin ≤ now
invariant [acq_zb_pend]
  P1OK → zb D ∧ zbKind D = acq ∧ zbExpect D = sVer ∧ ¬ sRel ∧
    sOwner = E ∧ pendValid E ∧ sWriter = pendNonce E → pendSend E + waitMin ≤ now

-- A waiter's view of the current record was taken after it was written.
invariant [obs_cur]
  P1OK → obsValid D ∧ obsVer D = sVer ∧ ¬ sRel ∧
    holds C ∧ sOwner = C ∧ sFence = myFence C → stamp C ≤ obsTime D
invariant [obs_rq]
  P1OK → obsValid D ∧ obsVer D = sVer ∧ ¬ sRel ∧
    sOwner = E ∧ sWriter = rqNonce E ∧ rqNonce E ≠ 0 → rqSend E ≤ obsTime D
invariant [obs_pend]
  P1OK → obsValid D ∧ obsVer D = sVer ∧ ¬ sRel ∧
    sOwner = E ∧ pendValid E ∧ sWriter = pendNonce E → pendSend E ≤ obsTime D
""".replace("P1OK", P1_ASSUMPTIONS)


def _clauses(text: str) -> list[tuple[str, str]]:
    """(name, whitespace-normalised text) of each `invariant [name] ...`."""
    out = []
    for block in re.split(r"\n(?=invariant \[)", text):
        m = re.match(r"invariant \[(\w+)\]", block.strip())
        if m:
            body = "\n".join(l for l in block.splitlines() if not l.lstrip().startswith("--"))
            out.append((m.group(1), " ".join(body.split())))
    return out


def p1_clauses() -> str:
    """INVARIANTS_P1 without the clauses INVARIANTS already has. A clause of
    the same name must have the same text there."""
    base = dict(_clauses(INVARIANTS))
    keep = []
    for block in re.split(r"\n(?=invariant \[|-- )", INVARIANTS_P1):
        m = re.match(r"invariant \[(\w+)\]", block.strip())
        if m and m.group(1) in base:
            text = dict(_clauses(block))[m.group(1)]
            if text != base[m.group(1)]:
                raise SystemExit(f"veil_spec.py: clause {m.group(1)} differs in INVARIANTS and INVARIANTS_P1")
            continue
        keep.append(block)
    return "\n".join(keep)


def spec_text(src: str, p1: bool = False) -> str:
    """The Spec module, or with `p1` the P1 module `DynamoLockP1`
    (cvc5 trusted)."""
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
            trust = "true" if p1 else "false"
            out.append(f"set_option veil.smt.trust {trust}\n"
                       "set_option veil.smt.timeout 30\n"
                       "set_option synthInstance.maxHeartbeats 1000000\n")
            if p1:
                line = "veil module DynamoLockP1"
        elif p1 and line.startswith("end DynamoLockProtocol"):
            line = "end DynamoLockP1"
        out.append(line)
    header = ("-- GENERATED by scripts/veil_spec.py from "
              "verification/veil/DynamoLock/Protocol.lean. Do not edit.\n")
    invariants = ASSUMPTIONS + INVARIANTS + (p1_clauses() if p1 else "")
    tail = "\n#gen_spec\n\n#check_invariants\n\n"
    tail += "end DynamoLockP1\n" if p1 else "#gen_theorems\n\nend DynamoLockProtocol\n"
    return header + "\n".join(out) + "\n" + invariants + tail


def main() -> int:
    args = [a for a in sys.argv[1:] if a != "--p1"]
    if len(args) != 2:
        print(__doc__, file=sys.stderr)
        return 2
    text = spec_text(Path(args[0]).read_text(), p1="--p1" in sys.argv)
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
