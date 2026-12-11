/-
The refinement theorem: every step of the Go core's model is matched by zero,
one or two steps of the same session in the Veil protocol model.

`step_sim` is stated for every core state, event, time and nonce. Its
hypotheses are the abstraction relation `R`, the event relation `E` (the
model's response slot holds what the event carries), the model's clock and
nonce counter agreeing with the core's arguments, and the protocol flags
being set as the core implements them (`Good`).

The core's step is `DynamoLock.M.step` (DynamoLockRefinement/Model.lean, a
textual copy of verification/goose/DynamoLock/Model.lean, which
verification/goose/DynamoLock/Proof/Core.lean proves the Go `Step` returns).
It is a pure function, so each case below computes the core's result and
then exhibits the model's steps.
-/
import DynamoLockRefinement.Relation

open Veil DynamoLockProtocol
open Perennial Perennial.DynamoLock.M

namespace DynamoLockRefinement

set_option maxHeartbeats 4000000

/-! ## Words -/

theorem w64_toNat_inj {a b : w64} : a.toNat = b.toNat ↔ a = b := BitVec.toNat_inj

theorem hasNext_iff (v : w64) : hasNext v = true ↔ v.toNat + 1 < 2 ^ 64 := by
  simp only [hasNext, decide_eq_true_eq, ne_eq]
  constructor
  · intro h
    rcases Nat.lt_or_ge (v.toNat + 1) (2 ^ 64) with h1 | h1
    · exact h1
    · exfalso; apply h; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  · intro h h'
    have := congrArg BitVec.toNat h'
    simp [BitVec.toNat_add] at this; omega

theorem add_one_toNat {v : w64} (h : v.toNat + 1 < 2 ^ 64) : (v + 1).toNat = v.toNat + 1 := by
  rw [BitVec.toNat_add]; simp; omega

theorem toNat_lt (v : w64) : v.toNat < 2 ^ 64 := v.isLt

theorem uintZ_le {a b : w64} : uint.Z a ≤ uint.Z b ↔ a.toNat ≤ b.toNat := by
  simp [uint.Z]

theorem uintZ_lt {a b : w64} : uint.Z a < uint.Z b ↔ a.toNat < b.toNat := by
  simp [uint.Z]

/-- The fence an acquisition writes (`decideW`'s `v`) is the model's expected
version plus one: it does not wrap, because `decideW` gives up first. -/
theorem fence_toNat {has : Bool} {v : w64} (h : ¬(has = true ∧ hasNext v = false)) :
    (if has = true then v + 1 else (1 : w64)).toNat = verN has v + 1 := by
  cases has
  · simp [verN]
  · have hn : hasNext v = true := by cases h' : hasNext v <;> simp_all
    rw [if_pos rfl, add_one_toNat ((hasNext_iff v).mp hn)]; simp [verN]

/-- The core's `mayWrite` implies the model's guard for `sendAcquire`. -/
theorem mayWrite_guard {cfg : Cfg} {obs : Obs} {now : w64} (h : mayWrite cfg obs now = true) :
    obs.Released' = true ∨ obs.At'.toNat + cfg.Lease'.toNat ≤ now.toNat := by
  simp only [mayWrite, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, uintZ_le] at h
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl h
  · right; rw [BitVec.toNat_sub_of_le h1] at h2; omega

/-! ## Facts the proofs share -/

/-- Unfolds a view and the procedures the action lemmas describe it by. -/
macro "vview" : tactic => `(tactic|
  simp only [view, View.clearResp, View.clearReq, View.clearRead, View.clearObs, View.clearPend,
    View.sendRead, View.observe, View.becomeHolder, View.trackPending, View.sendTimeOf,
    View.clearHold] at *)

/-- Closes an `R` or `CmdR` goal about a concrete core result. -/
macro "rfin" : tactic => `(tactic|
  (simp_all [R, HeldR, CurR, ObsR, PendR, CmdR, verN, mkIdle, mkReading, mkWaiting, mkWriting,
    mkHolding, mkRenewing, mkReleasing, cmd, cmdCas, res, acquired, sleepUntil, released,
    sessionWrite, zSent, zObs, zRecord,
    Perennial.cirello_io.dynamolock.v5.internal.core.Sent.zero_eq,
    Perennial.cirello_io.dynamolock.v5.internal.core.Observation.zero_eq,
    Perennial.cirello_io.dynamolock.v5.internal.core.Record.zero_eq]))

section
variable {cfg : Cfg} {th : VT} {c : Client} {s : VS} {me : w64}

/-- Giving up from any acquiring phase lands in the core's `Idle`. -/
theorem giveUp_idle (hph : s.phase c = .reading ∨ s.phase c = .waiting ∨ s.phase c = .acquiring)
    (hh : s.holds c = false) : Sim th c s (res mkIdle (cmd cNotAcquired)) := by
  obtain ⟨s', ha, hv, hnw, -⟩ := giveUp_sim (th := th) (c := c) (s := s) hph
  refine Sim.single ha ?_ ?_ hnw
  · rw [hv]; vview; rfin
  · rw [hv]; vview; rfin

/-- The waiter's decision (`decideW`) is simulated by giving up, sending the
conditional write, or (for a sleep) no step at all. -/
theorem decide_sim (hg : Good th cfg) {deadline : w64} {noWait : Bool} {obs : Obs}
    {hasPending : Bool} {pending : Snt} {now nonce : w64}
    (hph : s.phase c = .waiting) (hrq : s.rq c = .empty) (hrd : s.rd c = .empty)
    (hobs : ObsR true obs (view s c)) (hpend : PendR hasPending pending (view s c))
    (hh : s.holds c = false)
    (hnow : s.now = now.toNat) (hn : s.nonceCtr = nonce.toNat) (hn1 : 1 ≤ nonce.toNat) :
    Sim th c s (decideW cfg me deadline noWait obs hasPending pending now nonce) := by
  simp only [ObsR, ↓reduceIte] at hobs
  obtain ⟨hov, hver, hrel, htime, hpos, hzero⟩ := hobs
  simp only [view] at hov hver hrel htime
  unfold decideW
  split
  · exact giveUp_idle (Or.inr (Or.inl hph)) hh
  split
  · rename_i hmay
    split
    · exact giveUp_idle (Or.inr (Or.inl hph)) hh
    · rename_i hnext
      have h5 : s.obsRel c = true ∨ s.obsTime c + th.waitMin ≤ s.now := by
        rw [hg.waitMin, htime, hnow, hrel]; exact mayWrite_guard hmay
      have h6 : s.obsVer c < th.maxVer := by
        have := toNat_lt obs.Version'; have := hg.maxVer
        rw [hver]; simp only [verN]; split <;> omega
      obtain ⟨s', ha, hv, hnw, hnc⟩ :=
        sendAcquire_sim (th := th) (c := c) (s := s) hph hrq hrd hov h5 h6
      have hfence := fence_toNat hnext
      refine Sim.single ha ?_ ?_ hnw
      · rw [hv]
        apply R_writing rfl
        simp only [res, mkWriting, hfence]
        simp only [PendR, view] at hpend
        simp [CurR, PendR, View.clearObs, view, hver, hnow, hn, hn1, hh, hpend, hrd]
      · rw [hv]
        apply CmdR_cas rfl
        simp only [res, cmdCas, hfence]
        simp [View.clearObs, view, hver, hn, hnw, hnow]
  split
  · exact giveUp_idle (Or.inr (Or.inl hph)) hh
  · -- Not yet: sleep until the next poll, the lease's end, or the deadline.
    -- Sleeping takes no model step.
    apply Sim.stutter
    · apply R_waiting rfl
      simp only [mkWaiting, ObsR, ite_true, view]
      exact ⟨hph, hrq, hrd, ⟨hov, hver, hrel, htime, hpos, hzero⟩, hpend, hh⟩
    · exact CmdR_quiet (Or.inr rfl)

end

/-! ## Own writes: the core's `ownWrite` and the model's `tracked` -/

/-- Closes a goal about a concrete core result and a view built by the
model's procedures, from the hypotheses in context. -/
macro "fin" : tactic => `(tactic|
  (simp_all [res, mkIdle, mkReading, mkWaiting, mkWriting, mkHolding, mkRenewing, mkReleasing,
    cmd, cmdCas, acquired, released, sessionWrite, lost, abandon, hold, zSent, zObs, zRecord,
    Perennial.cirello_io.dynamolock.v5.internal.core.Sent.zero_eq,
    Perennial.cirello_io.dynamolock.v5.internal.core.Observation.zero_eq,
    Perennial.cirello_io.dynamolock.v5.internal.core.Record.zero_eq,
    HeldR, CurR, ObsR, PendR, verN, view, View.clearResp, View.clearReq, View.clearRead,
    View.clearObs, View.clearPend, View.sendRead, View.observe, View.becomeHolder,
    View.trackPending, View.sendTimeOf, View.clearHold, View.Tracked, Frame]))

section
variable {me : w64} {r : Rec} {cur : Snt} {hp : Bool} {p : Snt} {v : View}

/-- A write `ownWrite` recognises is one the model session tracks, by the
same nonce, and both date the lease from its send time. -/
theorem own_of_ownWrite (hcur : v.rqNonce = cur.Nonce'.toNat ∧ v.rqSend = cur.At'.toNat ∧
      1 ≤ cur.Nonce'.toNat) (hpend : PendR hp p v)
    (h : (ownWrite me r cur hp p).1 = true) :
    r.Owner' = me ∧ r.Released' = false ∧ v.Tracked r.Writer'.toNat ∧
      v.sendTimeOf r.Writer'.toNat = (ownWrite me r cur hp p).2.toNat := by
  obtain ⟨hn, hs, h1⟩ := hcur
  unfold ownWrite at h ⊢
  by_cases hc : writtenBy me r cur = true
  · simp only [writtenBy, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
    obtain ⟨⟨ho, hr⟩, hw⟩ := hc
    refine ⟨ho, hr, ?_, ?_⟩
    · exact ⟨by rw [hw]; omega, Or.inl (by rw [hw, hn])⟩
    · simp [View.sendTimeOf, writtenBy, ho, hr, hw, hn, hs]
  · simp only [hc] at h ⊢
    by_cases hq : (hp && writtenBy me r p) = true
    · simp only [hq] at h ⊢
      simp only [Bool.and_eq_true, writtenBy, decide_eq_true_eq, Bool.not_eq_true'] at hq
      obtain ⟨hpt, ⟨ho, hr⟩, hw⟩ := hq
      simp only [PendR, hpt, ↓reduceIte] at hpend
      obtain ⟨hpv, hpn, hps, hp1⟩ := hpend
      have hne : r.Writer'.toNat ≠ v.rqNonce := by
        intro he; apply hc
        simp only [writtenBy, ho, hr, decide_true, Bool.not_false, Bool.and_self, Bool.true_and,
          decide_eq_true_eq]
        apply BitVec.eq_of_toNat_eq; omega
      refine ⟨ho, hr, ?_, ?_⟩
      · exact ⟨by rw [hw]; omega, Or.inr ⟨hpv, by rw [hw, hpn]⟩⟩
      · simp [View.sendTimeOf, hne, hps]
    · simp [hq] at h

/-- A write `ownWrite` does not recognise is not one the model session
tracks as its own (named by it, live and with a tracked nonce). -/
theorem not_own_of_ownWrite (hcur : v.rqNonce = cur.Nonce'.toNat)
    (hpend : PendR hp p v) (h : (ownWrite me r cur hp p).1 = false) :
    ¬ (r.Owner' = me ∧ r.Released' = false ∧ v.Tracked r.Writer'.toNat) := by
  rintro ⟨ho, hr, hnz, ht⟩
  unfold ownWrite at h
  rcases ht with ht | ⟨hpv, ht⟩
  · have : writtenBy me r cur = true := by
      simp only [writtenBy, ho, hr, decide_true, Bool.not_false, Bool.and_self, Bool.true_and,
        decide_eq_true_eq]
      apply BitVec.eq_of_toNat_eq; omega
    simp [this] at h
  · cases hp
    · simp [PendR] at hpend; simp_all
    · simp only [PendR, ↓reduceIte] at hpend
      have : writtenBy me r p = true := by
        simp only [writtenBy, ho, hr, decide_true, Bool.not_false, Bool.and_self, Bool.true_and,
          decide_eq_true_eq]
        apply BitVec.eq_of_toNat_eq; omega
      simp only [this, Bool.true_and, ↓reduceIte] at h
      split at h <;> simp at h

end

/-! ## Observations -/

/-- What a response slot holding a present or absent record says about its
version and released flag, as `observe` stores them. -/
theorem RecR.obs {me : w64} {present : Bool} {x : Rec} {mine fence ver rel writer}
    (h : RecR me present x mine fence ver rel writer) :
    ver = verN present (if present then x.Version' else 0) ∧
      rel = (if present then x.Released' else true) ∧
      (present = true → 1 ≤ x.Version'.toNat) := by
  cases present <;> simp_all [RecR, verN]

/-- The model's wait-timer rule (`observe`) and the core's agree. -/
theorem obs_time {v : View} {hasPrev : Bool} {prev : Obs} (hprev : ObsR hasPrev prev v)
    {present : Bool} {x : Rec} (hx : present = true → 1 ≤ x.Version'.toNat) (now : w64) :
    (if (v.obsValid = true → ¬ v.obsVer = verN present (if present then x.Version' else 0))
      then now.toNat else v.obsTime) =
      (observe present x hasPrev prev now).At'.toNat := by
  cases hasPrev with
  | false =>
    simp only [ObsR, Bool.false_eq_true, ↓reduceIte] at hprev
    simp [hprev, DynamoLock.M.observe]
  | true =>
    simp only [ObsR, ↓reduceIte] at hprev
    obtain ⟨hov, hver, -, htime, hpos, hzero⟩ := hprev
    have key : verN prev.HasVersion' prev.Version' = verN present (if present then x.Version' else 0) ↔
        (prev.HasVersion' = present ∧ prev.Version' = (if present then x.Version' else 0)) := by
      cases hh : prev.HasVersion' <;> cases present <;> simp_all [verN, ← BitVec.toNat_inj] <;> omega
    by_cases heq : prev.HasVersion' = present ∧ prev.Version' = (if present then x.Version' else 0)
    · have hv := key.mpr heq
      have l : (if (v.obsValid = true → ¬ v.obsVer = verN present (if present then x.Version' else 0))
          then now.toNat else v.obsTime) = v.obsTime := by
        rw [if_neg]; intro h; exact h hov (hver ▸ hv)
      have r : (DynamoLock.M.observe present x true prev now).At' = prev.At' := by
        simp [DynamoLock.M.observe, heq.1, heq.2]
      rw [l, r, htime]
    · have hv : ¬ verN prev.HasVersion' prev.Version' = verN present (if present then x.Version' else 0) :=
        fun h => heq (key.mp h)
      have l : (if (v.obsValid = true → ¬ v.obsVer = verN present (if present then x.Version' else 0))
          then now.toNat else v.obsTime) = now.toNat := by
        rw [if_pos]; intro _; rw [hver]; exact hv
      have r : (DynamoLock.M.observe present x true prev now).At' = now := by
        simp only [DynamoLock.M.observe]
        rw [if_neg]
        simp only [Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
        exact heq
      rw [l, r]

/-- After the model's `observe` of a response, the view relates to the
core's observation of the same response. -/
theorem obsR_observe {v : View} {hasPrev : Bool} {prev : Obs} (hprev : ObsR hasPrev prev v)
    {me : w64} {present : Bool} {x : Rec} {mine fence ver rel writer}
    (hr : RecR me present x mine fence ver rel writer) (now : w64) :
    ObsR true (DynamoLock.M.observe present x hasPrev prev now) (v.observe ver rel now.toNat) := by
  obtain ⟨hver, hrel, hpos⟩ := RecR.obs hr
  have ht := obs_time hprev hpos now
  simp only [ObsR, ↓reduceIte]
  refine ⟨by simp [View.observe], ?_, ?_, ?_, ?_, ?_⟩
  · simp only [View.observe, DynamoLock.M.observe]; rw [hver]
  · simp only [View.observe, DynamoLock.M.observe]; rw [hrel]
  · simp only [View.observe]; rw [← ht, hver]
  · simp only [DynamoLock.M.observe]; intro h; simp_all
  · simp only [DynamoLock.M.observe]; intro h; simp_all

/-! ## One lemma per core state -/

section
variable {cfg : Cfg} {th : VT} {c : Client} {s : VS} {me : w64} {st : St} {ev : Ev}
  {now nonce : w64}

theorem stutter_nothing (hR : R st (view s c)) : Sim th c s (res st (cmd cNothing)) :=
  Sim.stutter hR (CmdR_quiet (Or.inl rfl))

theorem step_idle_sim (hk : st.Kind' = kIdle) (hph : s.phase c = .idle) (hrq : s.rq c = .empty)
    (hrd : s.rd c = .empty) (hov : s.obsValid c = false) (hpv : s.pendValid c = false)
    (hh : s.holds c = false) (hR : R st (view s c)) (hnow : s.now = now.toNat) :
    Sim th c s (step cfg me st ev now nonce) := by
  have he : step cfg me st ev now nonce = if ev.Kind' = evAcquire then
      read ev.Deadline' ev.NoWait' false zObs false zSent now else res st (cmd cNothing) := by
    simp [step, hk]
  rw [he]
  split
  · unfold DynamoLock.M.read
    split
    · exact Sim.stutter (R_idle rfl (by simp [view, hph, hrq, hrd, hov, hpv, hh]))
        (CmdR_idle (Or.inl rfl) (by simp [view, hph]))
    · obtain ⟨s', ha, hv, hnw, -⟩ := startAcquire_sim (th := th) hph hrq hrd
      refine Sim.single ha (R_reading rfl ?_) (CmdR_read rfl ?_ ?_) hnw <;> rw [hv] <;> fin
  · exact stutter_nothing hR

theorem step_reading_sim (hg : Good th cfg) (hk : st.Kind' = kReading)
    (hph : s.phase c = .reading) (hrq : s.rq c = .empty) (hrd : s.rd c ≠ .empty)
    (hobs : ObsR st.HasPrev' st.Prev' (view s c)) (hpend : PendR st.HasPending' st.Pending' (view s c))
    (hh : s.holds c = false) (hR : R st (view s c)) (hE : E me ev (view s c))
    (hnow : s.now = now.toNat) (hn : s.nonceCtr = nonce.toNat) (hn1 : 1 ≤ nonce.toNat) :
    Sim th c s (step cfg me st ev now nonce) := by
  have he : step cfg me st ev now nonce = stepReading cfg me st ev now nonce := by simp [step, hk]
  rw [he]; unfold stepReading
  split
  · rename_i hev
    obtain ⟨hans, hrec⟩ := hE.1 hev
    simp only [view] at hans
    split
    · -- The record is this attempt's pending write, landed late: it holds.
      rename_i hown
      simp only [Bool.and_eq_true] at hown
      obtain ⟨⟨hpr, hhp⟩, hwb⟩ := hown
      simp only [writtenBy, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hwb
      obtain ⟨⟨ho, hrl⟩, hw⟩ := hwb
      simp only [RecR, hpr, ↓reduceIte, view] at hrec
      simp only [PendR, hhp, ↓reduceIte, view] at hpend
      obtain ⟨hm, hf, hv, hrl', hwr, hv1⟩ := hrec
      obtain ⟨hpv, hpn, hps, hp1⟩ := hpend
      obtain ⟨s', ha, hv', hnw, -⟩ := recvAcquireRead_own_sim (th := th) (c := c) (s := s) hph hans
        (by simp [hm, ho]) (by simp [hrl', hrl]) hpv (by rw [hwr, hpn, hw]) (by rw [hwr, hw]; omega)
      refine Sim.single ha (R_holding rfl ?_) (CmdR_acquired rfl ?_ ?_) hnw <;> rw [hv'] <;> fin
    · -- Someone else's record: observe it, then the waiter's decision.
      rename_i hnot
      obtain ⟨hver, hrel, hpos⟩ := RecR.obs hrec
      have hno : ¬ (s.rdMine c = true ∧ s.rdRel c = false ∧ s.pendValid c = true ∧
          s.rdWriter c = s.pendNonce c ∧ s.rdWriter c ≠ 0) := by
        rintro ⟨hm, hrl, hpv, hwp, -⟩
        apply hnot
        cases hpr : ev.Present'
        · simp only [RecR, hpr, view] at hrec; simp_all
        · simp only [RecR, hpr, ↓reduceIte, view] at hrec
          obtain ⟨hm', -, -, hrl', hwr, -⟩ := hrec
          cases hhp : st.HasPending'
          · simp only [PendR, hhp, view] at hpend; simp_all
          · simp only [PendR, hhp, ↓reduceIte, view] at hpend
            obtain ⟨-, hpn, -, -⟩ := hpend
            simp only [Bool.true_and, writtenBy, Bool.and_eq_true, decide_eq_true_eq,
              Bool.not_eq_true']
            refine ⟨⟨by simp_all, by simp_all⟩, ?_⟩
            apply BitVec.eq_of_toNat_eq; omega
      obtain ⟨s₁, ha, hv, hnw, hnc⟩ :=
        recvAcquireRead_sim (th := th) (c := c) (s := s) hg.waitFromReceive hph hans hno
      have hobs₁ := obsR_observe hobs hrec now
      refine Sim.cons ha hnw (decide_sim hg ?_ ?_ ?_ ?_ ?_ ?_ (by rw [hnw, hnow]) (by rw [hnc, hn]) hn1)
      · have := congrArg View.phase hv; simp only [view] at this; rw [this]; rfl
      · have := congrArg View.rq hv; simp only [view] at this; rw [this]; fin
      · have := congrArg View.rd hv; simp only [view] at this; rw [this]; rfl
      · rw [hv, hnow]; exact hobs₁
      · rw [hv]; exact hpend
      · have := congrArg View.holds hv; simp only [view] at this; rw [this]; fin
  split
  · -- The read failed: read again, or give up past the deadline.
    rename_i _ hev
    have hrd' := hE.2.1 hev
    simp only [view] at hrd'
    unfold DynamoLock.M.read
    split
    · exact giveUp_idle (Or.inl hph) hh
    · obtain ⟨s', ha, hv, hnw, -⟩ := retryRead_sim (th := th) (c := c) (s := s) (Or.inl hph) hrd'
      refine Sim.single ha (R_reading rfl ?_) (CmdR_read rfl ?_ ?_) hnw <;> rw [hv]
      · exact ⟨by fin, by fin, by fin, hobs, hpend, by fin⟩
      all_goals fin
  · exact stutter_nothing hR

theorem step_waiting_sim (hg : Good th cfg) (hk : st.Kind' = kWaiting)
    (hph : s.phase c = .waiting) (hrq : s.rq c = .empty) (hrd : s.rd c = .empty)
    (hobs : ObsR true st.Prev' (view s c)) (hpend : PendR st.HasPending' st.Pending' (view s c))
    (hh : s.holds c = false) (hR : R st (view s c))
    (hnow : s.now = now.toNat) (hn : s.nonceCtr = nonce.toNat) (hn1 : 1 ≤ nonce.toNat) :
    Sim th c s (step cfg me st ev now nonce) := by
  have he : step cfg me st ev now nonce = stepWaiting cfg me st ev now nonce := by simp [step, hk]
  rw [he]; unfold stepWaiting
  split
  · split
    · exact decide_sim hg hph hrq hrd hobs hpend hh hnow hn hn1
    · unfold DynamoLock.M.read
      split
      · exact giveUp_idle (Or.inr (Or.inl hph)) hh
      · obtain ⟨s', ha, hv, hnw, -⟩ := poll_sim (th := th) (c := c) (s := s) hph hrd hrq
        refine Sim.single ha (R_reading rfl ?_) (CmdR_read rfl ?_ ?_) hnw <;> rw [hv]
        · exact ⟨by fin, by fin, by fin, hobs, hpend, by fin⟩
        all_goals fin
  · exact stutter_nothing hR

/-- `hold`: the core holds from a record it recognised as its own. -/
theorem hold_R {r : Rec} {t : w64} {v : View} (hph : v.phase = .holding) (hh : v.holds = true)
    (hf : v.myFence = r.Fence'.toNat) (hv : v.myVer = r.Version'.toNat) (hs : v.stamp = t.toNat)
    (hov : v.obsValid = false) (hpv : v.pendValid = false) (hrq : v.rq = .empty)
    (hrd : v.rd = .empty) : R (hold r t).S' v :=
  R_holding rfl ⟨⟨hph, hh, hf, hv, hs, hov, by simpa [PendR, hold, mkHolding, res] using hpv⟩,
    hrq, hrd⟩

theorem step_writing_sim (hg : Good th cfg) (hk : st.Kind' = kWriting)
    (hph : s.phase c = .acquiring) (hrq : s.rq c ≠ .empty) (hrd : s.rd c = .empty)
    (hexp : s.rqExpect c + 1 = st.Fence'.toNat) (hfen : s.rqFence c = st.Fence'.toNat)
    (hcur : CurR st (view s c)) (hov : s.obsValid c = false)
    (hpend : PendR st.HasPending' st.Pending' (view s c))
    (hh : s.holds c = false) (hR : R st (view s c)) (hE : E me ev (view s c))
    (hnow : s.now = now.toNat) (hn : s.nonceCtr = nonce.toNat) (hn1 : 1 ≤ nonce.toNat) :
    Sim th c s (step cfg me st ev now nonce) := by
  have he : step cfg me st ev now nonce = stepWriting cfg me st ev now nonce := by simp [step, hk]
  rw [he]; unfold stepWriting
  obtain ⟨hcs, hcn, hc1⟩ := hcur
  simp only [view] at hcs hcn
  split
  · -- The acquisition applied.
    rename_i hev
    obtain ⟨hans, hok⟩ := hE.2.2.1 hev
    simp only [view] at hans hok
    obtain ⟨s', ha, hv, hnw, -⟩ := recvAcquire_ok_sim (th := th) (c := c) (s := s)
      hg.stampAtSend hph hans hok
    refine Sim.single ha (R_holding rfl ?_) (CmdR_acquired rfl ?_ ?_) hnw <;> rw [hv] <;> fin
  split
  · rename_i _ hev
    obtain ⟨hans, hok, hrec⟩ := hE.2.2.2 hev
    simp only [view] at hans hok
    split
    · -- A conflict with this session's own earlier write: it holds.
      rename_i hown
      obtain ⟨hpr, hown⟩ := hown
      simp only [RecR, hpr, ↓reduceIte, view] at hrec
      obtain ⟨hm, hf, hv, hrl, hwr, hv1⟩ := hrec
      obtain ⟨ho, hr, htr, hst⟩ := own_of_ownWrite (v := view s c) ⟨hcn, hcs, hc1⟩ hpend hown
      obtain ⟨s', ha, hv', hnw, -⟩ := recvAcquire_own_sim (th := th) (c := c) (s := s)
        hg.checkWriter hg.resolveByWriter hph hans hok (by simp [hm, ho]) (by simp [hrl, hr])
        (by rw [hwr]; exact htr)
      refine Sim.single ha (hold_R ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) (CmdR_acquired rfl ?_ ?_) hnw <;>
        rw [hv']
      · fin
      · fin
      · simp [View.becomeHolder, View.clearReq, View.clearResp, View.clearObs, View.clearPend, hf]
      · simp [View.becomeHolder, View.clearReq, View.clearResp, View.clearObs, View.clearPend, hv]
      · simp only [View.becomeHolder, View.clearReq, View.clearResp, View.clearObs, View.clearPend]
        rw [hwr, hst]
      all_goals fin
    · -- Someone else's record: observe it, then the waiter's decision.
      rename_i hnot
      have hno : ¬ (s.rsMine c = true ∧ s.rsRel c = false ∧ (view s c).Tracked (s.rsWriter c)) := by
        rintro ⟨hm, hrl, htr⟩
        cases hpr : ev.Present'
        · simp only [RecR, hpr, view] at hrec; simp_all
        · simp only [RecR, hpr, ↓reduceIte, view] at hrec
          obtain ⟨hm', -, -, hrl', hwr, -⟩ := hrec
          have hown : (ownWrite me ev.Rec' st.Cur' st.HasPending' st.Pending').1 = false := by
            cases h : (ownWrite me ev.Rec' st.Cur' st.HasPending' st.Pending').1 <;> simp_all
          exact not_own_of_ownWrite (v := view s c) hcn hpend hown
            ⟨by simp_all, by simp_all, by rw [← hwr]; exact htr⟩
      obtain ⟨s₁, ha, hv, hnw, hnc⟩ :=
        recvAcquire_lost_sim (th := th) (c := c) (s := s) hg.checkWriter hph hans hok hno
      have hobs₁ := obsR_observe (hasPrev := false) (prev := zObs) (v := view s c)
        (by simp [ObsR, view, hov]) hrec now
      refine Sim.cons ha hnw (decide_sim hg ?_ ?_ ?_ ?_ ?_ ?_ (by rw [hnw, hnow]) (by rw [hnc, hn]) hn1)
      · have := congrArg View.phase hv; simp only [view] at this; rw [this]; rfl
      · have := congrArg View.rq hv; simp only [view] at this; rw [this]; rfl
      · have := congrArg View.rd hv; simp only [view] at this; rw [this]; fin
      · rw [hv, hnow]; exact hobs₁
      · rw [hv]; exact hpend
      · have := congrArg View.holds hv; simp only [view] at this; rw [this]; fin
  split
  · -- Unknown outcome: resolve by reading, or give up past the deadline.
    split
    · exact giveUp_idle (Or.inr (Or.inr hph)) hh
    · obtain ⟨s', ha, hv, hnw, -⟩ := acquireTimeout_sim (th := th) (c := c) (s := s) hph hrq hrd
      refine Sim.single ha (R_resolving rfl ?_) (CmdR_read rfl ?_ ?_) hnw <;> rw [hv]
      · exact ⟨by fin, by fin, by fin, by fin, ⟨by fin, by fin, by fin⟩, by fin, hpend, by fin⟩
      all_goals fin
  · exact stutter_nothing hR

theorem step_resolving_sim (hg : Good th cfg) (hk : st.Kind' = kResolving)
    (hph : s.phase c = .acquiring) (hrq : s.rq c = .empty) (hrd : s.rd c ≠ .empty)
    (hfen : s.rqFence c = st.Fence'.toNat)
    (hcur : CurR st (view s c)) (hov : s.obsValid c = false)
    (hpend : PendR st.HasPending' st.Pending' (view s c))
    (hh : s.holds c = false) (hR : R st (view s c)) (hE : E me ev (view s c))
    (hnow : s.now = now.toNat) (hn : s.nonceCtr = nonce.toNat) (hn1 : 1 ≤ nonce.toNat) :
    Sim th c s (step cfg me st ev now nonce) := by
  have he : step cfg me st ev now nonce = stepResolving cfg me st ev now nonce := by simp [step, hk]
  rw [he]; unfold stepResolving
  obtain ⟨hcs, hcn, hc1⟩ := hcur
  simp only [view] at hcs hcn
  split
  · rename_i hev
    obtain ⟨hans, hrec⟩ := hE.1 hev
    simp only [view] at hans
    split
    · -- The record is a write of this attempt: it holds.
      rename_i hown
      obtain ⟨hpr, hown⟩ := hown
      simp only [RecR, hpr, ↓reduceIte, view] at hrec
      obtain ⟨hm, hf, hv, hrl, hwr, hv1⟩ := hrec
      obtain ⟨ho, hr, htr, hst⟩ := own_of_ownWrite (v := view s c) ⟨hcn, hcs, hc1⟩ hpend hown
      obtain ⟨s', ha, hv', hnw, -⟩ := recvAcquireResolve_own_sim (th := th) (c := c) (s := s)
        hg.resolveByWriter hph hrq hans (by simp [hm, ho]) (by simp [hrl, hr])
        (by rw [hwr]; exact htr)
      refine Sim.single ha (hold_R ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) (CmdR_acquired rfl ?_ ?_) hnw <;>
        rw [hv']
      · fin
      · fin
      · simp [View.becomeHolder, View.clearReq, View.clearResp, View.clearRead, View.clearObs,
          View.clearPend, hf]
      · simp [View.becomeHolder, View.clearReq, View.clearResp, View.clearRead, View.clearObs,
          View.clearPend, hv]
      · simp only [View.becomeHolder, View.clearReq, View.clearResp, View.clearObs, View.clearPend,
          View.clearRead]
        rw [hwr, hst]
      all_goals fin
    · -- Not (yet) this attempt's: keep tracking the write, observe, decide.
      rename_i hnot
      have hno : ¬ (s.rdMine c = true ∧ s.rdRel c = false ∧ (view s c).Tracked (s.rdWriter c)) := by
        rintro ⟨hm, hrl, htr⟩
        cases hpr : ev.Present'
        · simp only [RecR, hpr, view] at hrec; simp_all
        · simp only [RecR, hpr, ↓reduceIte, view] at hrec
          obtain ⟨hm', -, -, hrl', hwr, -⟩ := hrec
          have hown : (ownWrite me ev.Rec' st.Cur' st.HasPending' st.Pending').1 = false := by
            cases h : (ownWrite me ev.Rec' st.Cur' st.HasPending' st.Pending').1 <;> simp_all
          exact not_own_of_ownWrite (v := view s c) hcn hpend hown
            ⟨by simp_all, by simp_all, by rw [← hwr]; exact htr⟩
      obtain ⟨s₁, ha, hv, hnw, hnc⟩ :=
        recvAcquireResolve_lost_sim (th := th) (c := c) (s := s) hg.waitFromReceive hph hrq hans hno
      have hobs₁ := obsR_observe (hasPrev := false) (prev := zObs)
        (v := (view s c).trackPending.clearObs) (by simp [ObsR, View.clearObs]) hrec now
      refine Sim.cons ha hnw (decide_sim hg ?_ ?_ ?_ ?_ ?_ ?_ (by rw [hnw, hnow]) (by rw [hnc, hn]) hn1)
      · have := congrArg View.phase hv; simp only [view] at this; rw [this]; rfl
      · have := congrArg View.rq hv; simp only [view] at this; rw [this]; rfl
      · have := congrArg View.rd hv; simp only [view] at this; rw [this]; rfl
      · rw [hv, hnow]; exact hobs₁
      · rw [hv]; simp [PendR, View.trackPending, View.clearObs, View.observe, View.clearRead,
          View.clearReq, View.clearResp, view, hcn, hcs, hc1]
      · have := congrArg View.holds hv; simp only [view] at this; rw [this]; fin
  split
  · rename_i _ hev
    have hrd' := hE.2.1 hev
    simp only [view] at hrd'
    split
    · exact giveUp_idle (Or.inr (Or.inr hph)) hh
    · obtain ⟨s', ha, hv, hnw, -⟩ := retryRead_sim (th := th) (c := c) (s := s)
        (Or.inr ⟨Or.inl hph, hrq⟩) hrd'
      refine Sim.single ha (R_resolving hk ?_) (CmdR_read rfl ?_ ?_) hnw <;> rw [hv]
      · exact ⟨by fin, by fin, by fin, by fin, ⟨by fin, by fin, hc1⟩, by fin, hpend, by fin⟩
      all_goals fin
  · exact stutter_nothing hR

/-! ### Holders -/

/-- A holder with no request out: what `releaseHeld` and `held` need. -/
structure Idle1 (s : VS) (c : Client) (fence version leaseStart : w64) (hasPending : Bool)
    (pending : Snt) : Prop where
  phase : s.phase c = .holding
  holds : s.holds c = true
  rq : s.rq c = .empty
  rd : s.rd c = .empty
  myFence : s.myFence c = fence.toNat
  myVer : s.myVer c = version.toNat
  stamp : s.stamp c = leaseStart.toNat
  obs : s.obsValid c = false
  pend : PendR hasPending pending (view s c)

theorem release_sim (hg : Good th cfg) {fence version leaseStart : w64} {hasPending : Bool}
    {pending : Snt} (hi : Idle1 s c fence version leaseStart hasPending pending)
    (hnow : s.now = now.toNat) (hn : s.nonceCtr = nonce.toNat) :
    Sim th c s (releaseHeld me fence version leaseStart hasPending pending nonce) := by
  obtain ⟨hph, hh, hrq, hrd, hf, hv, hs, hov, hpend⟩ := hi
  unfold releaseHeld
  split
  · have h4 : s.myVer c < th.maxVer := by
      have := toNat_lt version; have := hg.maxVer; rw [hv]; omega
    obtain ⟨s', ha, hv', hnw, -⟩ := sendRelease_sim (th := th) (c := c) (s := s) hph hrq hrd h4
    refine Sim.single ha (R_releasing rfl ?_) (CmdR_cas rfl ?_) hnw <;> rw [hv'] <;> fin
  · apply Sim.stutter (R_holding rfl ?_) (CmdR_quiet (Or.inl rfl))
    exact ⟨⟨by fin, by fin, by fin, by fin, by fin, by fin, hpend⟩, by fin, by fin⟩

theorem held_sim (hg : Good th cfg) {fence version leaseStart : w64} {hasPending : Bool}
    {pending : Snt} {release : Bool} (hi : Idle1 s c fence version leaseStart hasPending pending)
    (hnow : s.now = now.toNat) (hn : s.nonceCtr = nonce.toNat) :
    Sim th c s (held me fence version leaseStart hasPending pending release nonce) := by
  unfold held
  split
  · exact release_sim hg hi hnow hn
  · obtain ⟨hph, hh, hrq, hrd, hf, hv, hs, hov, hpend⟩ := hi
    apply Sim.stutter (R_holding rfl ?_) (CmdR_quiet (Or.inl rfl))
    exact ⟨⟨by fin, by fin, by fin, by fin, by fin, by fin, hpend⟩, by fin, by fin⟩

/-- `abandon`: the lease ran out with a write out; the model crashes the
session, which parks the write as one that may still land. -/
theorem abandon_sim {release : Bool} (hph : s.phase c = .holding) :
    Sim th c s (abandon release) := by
  obtain ⟨s', ha, hv, hnw, -⟩ := crash_sim (th := th) (c := c) (s := s) (by rw [hph]; decide)
  unfold abandon
  split <;>
    refine Sim.single ha (R_idle rfl ?_) (CmdR_idle (by simp [res, cmd]) ?_) hnw <;> rw [hv] <;> fin

theorem step_holding_sim (hg : Good th cfg) (hk : st.Kind' = kHolding) (hheld : HeldR st (view s c))
    (hrq : s.rq c = .empty) (hrd : s.rd c = .empty) (hR : R st (view s c))
    (hnow : s.now = now.toNat) (hn : s.nonceCtr = nonce.toNat) (hn1 : 1 ≤ nonce.toNat) :
    Sim th c s (step cfg me st ev now nonce) := by
  have he : step cfg me st ev now nonce = stepHolding me st ev now nonce := by simp [step, hk]
  rw [he]; unfold stepHolding
  obtain ⟨hph, hh, hf, hv, hs, hov, hpend⟩ := hheld
  simp only [view] at hph hh hf hv hs hov
  have hi : Idle1 s c st.Fence' st.Version' st.LeaseStart' st.HasPending' st.Pending' :=
    ⟨hph, hh, hrq, hrd, hf, hv, hs, hov, hpend⟩
  split
  · split
    · rename_i _ hnext
      have hnx := (hasNext_iff _).mp hnext
      have h4 : s.myVer c < th.maxVer := by have := hg.maxVer; rw [hv]; omega
      obtain ⟨s', ha, hv', hnw, -⟩ := sendHeartbeat_sim (th := th) (c := c) (s := s) hph hrq hrd h4
      refine Sim.single ha (R_renewing rfl ?_) (CmdR_cas rfl ?_) hnw <;> rw [hv']
      · exact ⟨⟨by fin, by fin, by fin, by fin, by fin, by fin, hpend⟩, by fin, by fin, by fin,
          ⟨by fin, by fin, hn1⟩, by fin⟩
      · fin
    · exact stutter_nothing hR
  split
  · exact release_sim hg hi hnow hn
  · exact stutter_nothing hR

theorem step_renewing_sim (hg : Good th cfg) (hk : st.Kind' = kRenewing)
    (hheld : HeldR st (view s c)) (hrq : s.rq c ≠ .empty) (hrd : s.rd c = .empty)
    (hexp : s.rqExpect c = st.Version'.toNat) (hcur : CurR st (view s c))
    (hnx : st.Version'.toNat + 1 < 2 ^ 64) (hR : R st (view s c)) (hE : E me ev (view s c))
    (hnow : s.now = now.toNat) (hn : s.nonceCtr = nonce.toNat) :
    Sim th c s (step cfg me st ev now nonce) := by
  have he : step cfg me st ev now nonce = stepRenewing cfg me st ev now nonce := by simp [step, hk]
  rw [he]; unfold stepRenewing
  obtain ⟨hph, hh, hf, hv, hs, hov, hpend⟩ := hheld
  simp only [view] at hph hh hf hv hs hov
  obtain ⟨hcs, hcn, hc1⟩ := hcur
  simp only [view] at hcs hcn
  split
  · -- The heartbeat applied.
    rename_i hev
    obtain ⟨hans, hok⟩ := hE.2.2.1 hev
    simp only [view] at hans hok
    obtain ⟨s₁, ha, hv₁, hnw, hnc⟩ := recvHeartbeat_ok_sim (th := th) (c := c) (s := s)
      hg.stampAtSend hph hans hok
    have hb : (bump st.Version').toNat = st.Version'.toNat + 1 := by
      have : hasNext st.Version' = true := (hasNext_iff _).mpr hnx
      simp only [bump, this, ↓reduceIte]; exact add_one_toNat hnx
    refine Sim.cons ha hnw (held_sim hg ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ (by rw [hnw, hnow])
      (by rw [hnc, hn]))
    all_goals (have := congrArg (fun v => v) hv₁; simp only [view] at this)
    · have := congrArg View.phase hv₁; simp only [view] at this; rw [this]; fin
    · have := congrArg View.holds hv₁; simp only [view] at this; rw [this]; fin
    · have := congrArg View.rq hv₁; simp only [view] at this; rw [this]; fin
    · have := congrArg View.rd hv₁; simp only [view] at this; rw [this]; fin
    · have := congrArg View.myFence hv₁; simp only [view] at this; rw [this]; fin
    · have := congrArg View.myVer hv₁; simp only [view] at this; rw [this, hb]; fin
    · have := congrArg View.stamp hv₁; simp only [view] at this; rw [this]; fin
    · have := congrArg View.obsValid hv₁; simp only [view] at this; rw [this]; fin
    · rw [hv₁]; exact hpend
  split
  · rename_i _ hev
    obtain ⟨hans, hok, hrec⟩ := hE.2.2.2 hev
    simp only [view] at hans hok
    split
    · -- Not this session's record (absent, or another fence): lost.
      rename_i hne
      have h4 : ¬ (s.rsMine c = true ∧ s.rsFence c = s.myFence c ∧ s.rsRel c = false) := by
        rintro ⟨-, hfe, hrl⟩
        cases hpr : ev.Present'
        · simp only [RecR, hpr, view] at hrec; simp_all
        · simp only [RecR, hpr, ↓reduceIte, view] at hrec
          obtain ⟨-, hf', -, -, -, -⟩ := hrec
          simp only [hpr, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hne
          exact hne (BitVec.eq_of_toNat_eq (by omega))
      obtain ⟨s', ha, hv', hnw, -⟩ := recvHeartbeat_lost_sim (th := th) (c := c) (s := s)
        hg.checkFence hg.checkWriter hph hans hok h4
      refine Sim.single ha (R_idle rfl ?_) (CmdR_idle (by simp [lost, res, cmd]) ?_) hnw <;>
        rw [hv'] <;> fin
    · rename_i hne
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or] at hne
      obtain ⟨hpr, hfe⟩ := hne
      have hpr' : ev.Present' = true := by simpa using hpr
      have hfe' : ev.Rec'.Fence' = st.Fence' := by simpa using hfe
      simp only [RecR, hpr', ↓reduceIte, view] at hrec
      obtain ⟨hm, hf', hv', hrl, hwr, hv1⟩ := hrec
      dsimp only
      split
      · -- A write of this session it tracks: date the lease from it.
        rename_i hown
        obtain ⟨ho, hr, htr, hst⟩ := own_of_ownWrite (v := view s c) ⟨hcn, hcs, hc1⟩ hpend hown
        obtain ⟨s₁, ha, hv₁, hnw, hnc⟩ := recvHeartbeat_own_sim (th := th) (c := c) (s := s)
          hg.checkFence hg.checkWriter hg.resolveByWriter hph hans hok (by simp [hm, ho])
          (by rw [hf', hf, hfe']) (by simp [hrl, hr]) (by rw [hwr]; exact htr)
        refine Sim.cons ha hnw (held_sim hg ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ (by rw [hnw, hnow])
          (by rw [hnc, hn]))
        · have := congrArg View.phase hv₁; simp only [view] at this; rw [this]; fin
        · have := congrArg View.holds hv₁; simp only [view] at this; rw [this]; fin
        · have := congrArg View.rq hv₁; simp only [view] at this; rw [this]; fin
        · have := congrArg View.rd hv₁; simp only [view] at this; rw [this]; fin
        · have := congrArg View.myFence hv₁; simp only [view] at this; rw [this]; fin
        · have := congrArg View.myVer hv₁; simp only [view] at this; rw [this]; fin
        · have := congrArg View.stamp hv₁; simp only [view] at this; rw [this, hwr]
          simp only [View.clearReq, View.clearResp, View.clearPend]; exact hst
        · have := congrArg View.obsValid hv₁; simp only [view] at this; rw [this]; fin
        · rw [hv₁]; fin
      split
      · -- A record of this session no tracked write produced: keep the lease start.
        rename_i hown hom
        have hnt : ¬ (view s c).Tracked (s.rsWriter c) := by
          intro htr
          have hown' : (ownWrite me ev.Rec' st.Cur' st.HasPending' st.Pending').1 = false := by
            cases h : (ownWrite me ev.Rec' st.Cur' st.HasPending' st.Pending').1 <;> simp_all
          exact not_own_of_ownWrite (v := view s c) hcn hpend hown'
            ⟨hom.1, by simpa using hom.2, by rw [← hwr]; exact htr⟩
        obtain ⟨s₁, ha, hv₁, hnw, hnc⟩ := recvHeartbeat_untracked_sim (th := th) (c := c) (s := s)
          hg.checkFence hg.checkWriter hph hans hok (by simp [hm, hom.1]) (by rw [hf', hf, hfe'])
          (by rw [hrl]; simpa using hom.2) hnt
        refine Sim.cons ha hnw (held_sim hg ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ (by rw [hnw, hnow])
          (by rw [hnc, hn]))
        · have := congrArg View.phase hv₁; simp only [view] at this; rw [this]; fin
        · have := congrArg View.holds hv₁; simp only [view] at this; rw [this]; fin
        · have := congrArg View.rq hv₁; simp only [view] at this; rw [this]; fin
        · have := congrArg View.rd hv₁; simp only [view] at this; rw [this]; fin
        · have := congrArg View.myFence hv₁; simp only [view] at this; rw [this]; fin
        · have := congrArg View.myVer hv₁; simp only [view] at this; rw [this]; fin
        · have := congrArg View.stamp hv₁; simp only [view] at this; rw [this]; fin
        · have := congrArg View.obsValid hv₁; simp only [view] at this; rw [this]; fin
        · rw [hv₁]; exact hpend
      · -- Another owner's, or released: lost.
        rename_i _ hom
        have h4 : ¬ (s.rsMine c = true ∧ s.rsFence c = s.myFence c ∧ s.rsRel c = false) := by
          rintro ⟨hmi, -, hrl'⟩
          apply hom
          refine ⟨?_, ?_⟩
          · simpa [hm] using hmi
          · simp [← hrl, hrl']
        obtain ⟨s', ha, hv'', hnw, -⟩ := recvHeartbeat_lost_sim (th := th) (c := c) (s := s)
          hg.checkFence hg.checkWriter hph hans hok h4
        refine Sim.single ha (R_idle rfl ?_) (CmdR_idle (by simp [lost, res, cmd]) ?_) hnw <;>
          rw [hv''] <;> fin
  split
  · -- Unknown outcome: resolve by reading while the lease lasts.
    split
    · exact abandon_sim hph
    · obtain ⟨s', ha, hv', hnw, -⟩ := heartbeatTimeout_sim (th := th) (c := c) (s := s) hph hrq hrd
      refine Sim.single ha (R_renewResolving rfl ?_) (CmdR_read rfl ?_ ?_) hnw <;> rw [hv']
      · exact ⟨⟨by fin, by fin, by fin, by fin, by fin, by fin, hpend⟩, by fin, by fin,
          ⟨by fin, by fin, hc1⟩⟩
      all_goals fin
  split
  · -- A release asked for while the heartbeat is out: remembered.
    apply Sim.stutter (R_renewing rfl ?_) (CmdR_quiet (Or.inl rfl))
    exact ⟨⟨by fin, by fin, by fin, by fin, by fin, by fin, hpend⟩, by fin, by fin, by fin,
      ⟨by fin, by fin, hc1⟩, by fin⟩
  · exact stutter_nothing hR

/-- Closes the nine fields of `Idle1` for the state after a session action
whose view equation is `hv`. -/
macro "idle1" hv:ident : tactic => `(tactic| (
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := congrArg View.phase $hv; simp only [view] at this; rw [this]; fin
  · have := congrArg View.holds $hv; simp only [view] at this; rw [this]; fin
  · have := congrArg View.rq $hv; simp only [view] at this; rw [this]; fin
  · have := congrArg View.rd $hv; simp only [view] at this; rw [this]; fin
  · have := congrArg View.myFence $hv; simp only [view] at this; rw [this]; fin
  · have := congrArg View.myVer $hv; simp only [view] at this; rw [this]; fin
  · have := congrArg View.stamp $hv; simp only [view] at this; rw [this]; fin
  · have := congrArg View.obsValid $hv; simp only [view] at this; rw [this]; fin
  · rw [$hv:ident]; fin))

theorem step_renewResolving_sim (hg : Good th cfg) (hk : st.Kind' = kRenewResolving)
    (hheld : HeldR st (view s c)) (hrq : s.rq c = .empty) (hrd : s.rd c ≠ .empty)
    (hcur : CurR st (view s c)) (hR : R st (view s c)) (hE : E me ev (view s c))
    (hnow : s.now = now.toNat) (hn : s.nonceCtr = nonce.toNat) :
    Sim th c s (step cfg me st ev now nonce) := by
  have he : step cfg me st ev now nonce = stepRenewResolving cfg me st ev now nonce := by
    simp [step, hk]
  rw [he]; unfold stepRenewResolving
  obtain ⟨hph, hh, hf, hv, hs, hov, hpend⟩ := hheld
  simp only [view] at hph hh hf hv hs hov
  obtain ⟨hcs, hcn, hc1⟩ := hcur
  simp only [view] at hcs hcn
  split
  · rename_i hev
    obtain ⟨hans, hrec⟩ := hE.1 hev
    simp only [view] at hans
    split
    · -- Not this session's record: lost.
      rename_i hne
      have h4 : ¬ (s.rdMine c = true ∧ s.rdFence c = s.myFence c ∧ s.rdRel c = false) := by
        rintro ⟨hmi, hfe, hrl⟩
        cases hpr : ev.Present'
        · simp only [RecR, hpr, view] at hrec; simp_all
        · simp only [RecR, hpr, ↓reduceIte, view] at hrec
          obtain ⟨hm, hf', -, hrl', -, -⟩ := hrec
          have ho : ev.Rec'.Owner' = me := by simpa [hm] using hmi
          have hfe' : ev.Rec'.Fence' = st.Fence' := BitVec.eq_of_toNat_eq (by omega)
          have hr : ev.Rec'.Released' = false := by rw [← hrl', hrl]
          simp [hpr, ho, hfe', hr] at hne
      obtain ⟨s', ha, hv', hnw, -⟩ := recvHeartbeatResolve_lost_sim (th := th) (c := c) (s := s)
        hg.checkFence hph hrq hans h4
      refine Sim.single ha (R_idle rfl ?_) (CmdR_idle (by simp [lost, res, cmd]) ?_) hnw <;>
        rw [hv'] <;> fin
    · rename_i hne
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or] at hne
      obtain ⟨⟨⟨hpr, ho⟩, hfe⟩, hrl0⟩ := hne
      have hpr' : ev.Present' = true := by simpa using hpr
      have ho' : ev.Rec'.Owner' = me := by simpa using ho
      have hfe' : ev.Rec'.Fence' = st.Fence' := by simpa using hfe
      have hrl0' : ev.Rec'.Released' = false := by simpa using hrl0
      simp only [RecR, hpr', ↓reduceIte, view] at hrec
      obtain ⟨hm, hf', hv', hrl, hwr, hv1⟩ := hrec
      have hmine : s.rdMine c = true := by simp [hm, ho']
      have hfm : s.rdFence c = s.myFence c := by rw [hf', hf, hfe']
      have hrel : s.rdRel c = false := by rw [hrl, hrl0']
      split
      · -- Not landed yet: track the write, it may still land.
        rename_i heq
        obtain ⟨s₁, ha, hv₁, hnw, hnc⟩ := recvHeartbeatResolve_pending_sim (th := th) (c := c)
          (s := s) hg.checkFence hph hrq hans hmine hfm hrel (by rw [hv', hv, heq])
        refine Sim.cons ha hnw (held_sim hg ?_ (by rw [hnw, hnow]) (by rw [hnc, hn]))
        idle1 hv₁
      dsimp only
      rename_i hne'
      have hvne : s.rdVer c ≠ s.myVer c := by
        rw [hv', hv]; intro h; exact hne' (BitVec.eq_of_toNat_eq h)
      split
      · -- A write of this session it tracks landed: date the lease from it.
        rename_i hown
        obtain ⟨-, -, htr, hst⟩ := own_of_ownWrite (v := view s c) ⟨hcn, hcs, hc1⟩ hpend hown
        obtain ⟨s₁, ha, hv₁, hnw, hnc⟩ := recvHeartbeatResolve_landed_sim (th := th) (c := c)
          (s := s) hg.checkFence hg.resolveByWriter hph hrq hans hmine hfm hrel hvne
          (by rw [hwr]; exact htr)
        refine Sim.cons ha hnw (held_sim hg ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ (by rw [hnw, hnow])
          (by rw [hnc, hn]))
        · have := congrArg View.phase hv₁; simp only [view] at this; rw [this]; fin
        · have := congrArg View.holds hv₁; simp only [view] at this; rw [this]; fin
        · have := congrArg View.rq hv₁; simp only [view] at this; rw [this]; fin
        · have := congrArg View.rd hv₁; simp only [view] at this; rw [this]; fin
        · have := congrArg View.myFence hv₁; simp only [view] at this; rw [this]; fin
        · have := congrArg View.myVer hv₁; simp only [view] at this; rw [this]; fin
        · have := congrArg View.stamp hv₁; simp only [view] at this; rw [this, hwr]
          simp only [View.clearReq, View.clearResp, View.clearPend, View.clearRead]; exact hst
        · have := congrArg View.obsValid hv₁; simp only [view] at this; rw [this]; fin
        · rw [hv₁]; fin
      · -- A write of this session it no longer tracks landed: keep the lease start.
        rename_i hown
        have hnt : ¬ (view s c).Tracked (s.rdWriter c) := by
          intro htr
          have hown' : (ownWrite me ev.Rec' st.Cur' st.HasPending' st.Pending').1 = false := by
            cases h : (ownWrite me ev.Rec' st.Cur' st.HasPending' st.Pending').1 <;> simp_all
          exact not_own_of_ownWrite (v := view s c) hcn hpend hown'
            ⟨ho', hrl0', by rw [← hwr]; exact htr⟩
        obtain ⟨s₁, ha, hv₁, hnw, hnc⟩ := recvHeartbeatResolve_untracked_sim (th := th) (c := c)
          (s := s) hg.checkFence hph hrq hans hmine hfm hrel hvne hnt
        refine Sim.cons ha hnw (held_sim hg ?_ (by rw [hnw, hnow]) (by rw [hnc, hn]))
        idle1 hv₁
  split
  · rename_i _ hev
    have hrd' := hE.2.1 hev
    simp only [view] at hrd'
    split
    · exact abandon_sim hph
    · obtain ⟨s', ha, hv', hnw, -⟩ := retryRead_sim (th := th) (c := c) (s := s)
        (Or.inr ⟨Or.inr hph, hrq⟩) hrd'
      refine Sim.single ha (R_renewResolving hk ?_) (CmdR_read rfl ?_ ?_) hnw <;> rw [hv']
      · exact ⟨⟨by fin, by fin, by fin, by fin, by fin, by fin, hpend⟩, by fin, by fin,
          ⟨by fin, by fin, hc1⟩⟩
      all_goals fin
  split
  · -- A release asked for while resolving: remembered.
    apply Sim.stutter (R_renewResolving rfl ?_) (CmdR_quiet (Or.inl rfl))
    exact ⟨⟨by fin, by fin, by fin, by fin, by fin, by fin, hpend⟩, by fin, by fin,
      ⟨by fin, by fin, hc1⟩⟩
  · exact stutter_nothing hR

theorem step_releasing_sim (hk : st.Kind' = kReleasing) (hph : s.phase c = .releasing)
    (hrq : s.rq c ≠ .empty) (hrd : s.rd c = .empty) (hh : s.holds c = false)
    (hov : s.obsValid c = false) (hpv : s.pendValid c = false) (hR : R st (view s c)) :
    Sim th c s (step cfg me st ev now nonce) := by
  have he : step cfg me st ev now nonce = stepReleasing st ev := by simp [step, hk]
  rw [he]; unfold stepReleasing
  obtain ⟨s', ha, hv, hnw, -⟩ := finishRelease_sim (th := th) (c := c) (s := s) hph hrq
  split
  · refine Sim.single ha (R_idle rfl ?_) (CmdR_idle (by simp [released, res]) ?_) hnw <;>
      rw [hv] <;> fin
  split
  · refine Sim.single ha (R_idle rfl ?_) (CmdR_idle (by simp [res, cmd]) ?_) hnw <;>
      rw [hv] <;> fin
  · exact stutter_nothing hR

end

/-! ## The refinement theorem -/

section
variable {cfg : Cfg} {th : VT} {c : Client} {s : VS} {me : w64} {st : St} {ev : Ev}
  {now nonce : w64}

/-- **Refinement.** For every core state, event, time and nonce: if the core
state relates to session `c` of the model (`R`), the model's response slots
hold what the event carries (`E`), the model's clock is the core's `now`
and its next nonce is the core's `nonce` (fresh, non-zero), and the protocol
flags are as the core implements them (`Good`), then the core's step is
matched by zero, one or two of session `c`'s model actions. The model state
reached relates to the core's new state, and the model session has sent
what the core's command asks for. -/
theorem step_sim (hg : Good th cfg) (hR : R st (view s c)) (hE : E me ev (view s c))
    (hnow : s.now = now.toNat) (hn : s.nonceCtr = nonce.toNat) (hn1 : 1 ≤ nonce.toNat) :
    Sim th c s (step cfg me st ev now nonce) := by
  rcases R_cases hR with
    ⟨hk, hph, hrq, hrd, hov, hpv, hh⟩ | ⟨hk, hph, hrq, hrd, hobs, hpend, hh⟩ |
    ⟨hk, hph, hrq, hrd, hobs, hpend, hh⟩ |
    ⟨hk, hph, hrq, hrd, hexp, hfen, hcur, hov, hpend, hh⟩ |
    ⟨hk, hph, hrq, hrd, hfen, hcur, hov, hpend, hh⟩ | ⟨hk, hheld, hrq, hrd⟩ |
    ⟨hk, hheld, hrq, hrd, hexp, hcur, hnx⟩ | ⟨hk, hheld, hrq, hrd, hcur⟩ |
    ⟨hk, hph, hrq, hrd, hh, hov, hpv⟩
  · exact step_idle_sim hk hph hrq hrd hov hpv hh hR hnow
  · exact step_reading_sim hg hk hph hrq hrd hobs hpend hh hR hE hnow hn hn1
  · exact step_waiting_sim hg hk hph hrq hrd hobs hpend hh hR hnow hn hn1
  · exact step_writing_sim hg hk hph hrq hrd hexp hfen hcur hov hpend hh hR hE hnow hn hn1
  · exact step_resolving_sim hg hk hph hrq hrd hfen hcur hov hpend hh hR hE hnow hn hn1
  · exact step_holding_sim hg hk hheld hrq hrd hR hnow hn hn1
  · exact step_renewing_sim hg hk hheld hrq hrd hexp hcur hnx hR hE hnow hn
  · exact step_renewResolving_sim hg hk hheld hrq hrd hcur hR hE hnow hn
  · exact step_releasing_sim hk hph hrq hrd hh hov hpv hR

/-- The core's lease check implies the model's `valid` (the predicate P1 is
stated over), when the model's `holdMax` is the core's hold window. -/
theorem is_valid_sim (hhold : th.holdMax = cfg.Hold'.toNat) (hR : R st (view s c))
    (hnow : s.now = now.toNat) (h : isValid cfg st now = true) :
    s.holds c = true ∧ s.now ≤ s.stamp c + th.holdMax := by
  unfold isValid at h
  split at h
  · rename_i hk
    simp only [Bool.and_eq_true, decide_eq_true_eq, uintZ_le] at h
    obtain ⟨h1, h2⟩ := h
    rw [BitVec.toNat_sub_of_le h1] at h2
    have hheld : HeldR st (view s c) := by
      rcases R_cases hR with ⟨hk', -⟩ | ⟨hk', -⟩ | ⟨hk', -⟩ | ⟨hk', -⟩ | ⟨hk', -⟩ |
        ⟨-, hh, -⟩ | ⟨-, hh, -⟩ | ⟨-, hh, -⟩ | ⟨hk', -⟩ <;>
        first | exact hh | (rcases hk with hk | hk | hk <;> rw [hk] at hk' <;> simp at hk')
    obtain ⟨-, hh, -, -, hs, -, -⟩ := hheld
    simp only [view] at hh hs
    exact ⟨hh, by rw [hnow, hs, hhold]; exact Nat.sub_le_iff_le_add'.mp h2⟩
  · simp at h

end

end DynamoLockRefinement
