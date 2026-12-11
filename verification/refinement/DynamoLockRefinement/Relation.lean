/-
The abstraction relation between the Go core's state and one Veil session.

`R st v` says that the core state `st` (`DynamoLock.M`'s `State`, the Goose
structure the Go core's `State` becomes) and the Veil session view `v`
describe the same session. The event relation `E` says what the Veil response
slots hold when the core receives an event, and `CmdR` says that the Veil
session sent what the core asked its driver to send.

Conventions: the core's flat `State` carries a kind tag, and only the fields
that kind uses mean anything; an absent record is version 0 and released in
the model, and `Present = false` in the core; words map to their `toNat`
values (`uint.Z` is that value as an integer); nonces are the same numbers on
both sides, and nonce 0 means "none". The core's `me` is its owner id. With
sessions of one process sharing it (the model's `shareOwner`), several model
sessions run cores with the same `me`.
-/
import DynamoLockRefinement.Veil
import DynamoLockRefinement.Model

open Veil DynamoLockProtocol
open Perennial Perennial.DynamoLock.M

namespace DynamoLockRefinement

abbrev Cfg := Perennial.cirello_io.dynamolock.v5.internal.core.Config
abbrev Rec := Perennial.cirello_io.dynamolock.v5.internal.core.Record
abbrev Snt := Perennial.cirello_io.dynamolock.v5.internal.core.Sent
abbrev Obs := Perennial.cirello_io.dynamolock.v5.internal.core.Observation
abbrev St := Perennial.cirello_io.dynamolock.v5.internal.core.State
abbrev Ev := Perennial.cirello_io.dynamolock.v5.internal.core.Event
abbrev Cmd := Perennial.cirello_io.dynamolock.v5.internal.core.Command
abbrev Res := Perennial.cirello_io.dynamolock.v5.internal.core.Result

/-- A record version as the model stores it: absent is 0. -/
def verN (has : Bool) (v : w64) : Nat := if has then v.toNat else 0

/-- A previous observation, if the core has one (`hasPrev`). A present
version is at least 1, and an absent one is stored as 0, as `observe` does. -/
def ObsR (hasPrev : Bool) (p : Obs) (v : View) : Prop :=
  if hasPrev then
    v.obsValid = true ∧ v.obsVer = verN p.HasVersion' p.Version' ∧ v.obsRel = p.Released' ∧
      v.obsTime = p.At'.toNat ∧ (p.HasVersion' = true → 1 ≤ p.Version'.toNat) ∧
      (p.HasVersion' = false → p.Version' = 0)
  else v.obsValid = false

/-- An earlier write whose outcome was Unknown, if the core has one. -/
def PendR (hasPending : Bool) (q : Snt) (v : View) : Prop :=
  if hasPending then
    v.pendValid = true ∧ v.pendNonce = q.Nonce'.toNat ∧ v.pendSend = q.At'.toNat ∧ 1 ≤ q.Nonce'.toNat
  else v.pendValid = false

/-- The fields every holder state relates. -/
def HeldR (st : St) (v : View) : Prop :=
  v.phase = .holding ∧ v.holds = true ∧ v.myFence = st.Fence'.toNat ∧
    v.myVer = st.Version'.toNat ∧ v.stamp = st.LeaseStart'.toNat ∧ v.obsValid = false ∧
    PendR st.HasPending' st.Pending' v

/-- The current request, while the core tracks it. -/
def CurR (st : St) (v : View) : Prop :=
  v.rqSend = st.Cur'.At'.toNat ∧ v.rqNonce = st.Cur'.Nonce'.toNat ∧ 1 ≤ st.Cur'.Nonce'.toNat

def R (st : St) (v : View) : Prop :=
  (st.Kind' = kIdle ∧
    v.phase = .idle ∧ v.rq = .empty ∧ v.rd = .empty ∧ v.obsValid = false ∧ v.pendValid = false ∧
    v.holds = false) ∨
  (st.Kind' = kReading ∧
    v.phase = .reading ∧ v.rq = .empty ∧ v.rd ≠ .empty ∧ ObsR st.HasPrev' st.Prev' v ∧
    PendR st.HasPending' st.Pending' v ∧ v.holds = false) ∨
  (st.Kind' = kWaiting ∧
    v.phase = .waiting ∧ v.rq = .empty ∧ v.rd = .empty ∧ ObsR true st.Prev' v ∧
    PendR st.HasPending' st.Pending' v ∧ v.holds = false) ∨
  (st.Kind' = kWriting ∧
    v.phase = .acquiring ∧ v.rq ≠ .empty ∧ v.rd = .empty ∧ v.rqExpect + 1 = st.Fence'.toNat ∧
    v.rqFence = st.Fence'.toNat ∧ CurR st v ∧ v.obsValid = false ∧
    PendR st.HasPending' st.Pending' v ∧ v.holds = false) ∨
  (st.Kind' = kResolving ∧
    v.phase = .acquiring ∧ v.rq = .empty ∧ v.rd ≠ .empty ∧ v.rqFence = st.Fence'.toNat ∧
    CurR st v ∧ v.obsValid = false ∧ PendR st.HasPending' st.Pending' v ∧ v.holds = false) ∨
  (st.Kind' = kHolding ∧ HeldR st v ∧ v.rq = .empty ∧ v.rd = .empty) ∨
  (st.Kind' = kRenewing ∧ HeldR st v ∧ v.rq ≠ .empty ∧ v.rd = .empty ∧
    v.rqExpect = st.Version'.toNat ∧ CurR st v ∧ st.Version'.toNat + 1 < 2 ^ 64) ∨
  (st.Kind' = kRenewResolving ∧ HeldR st v ∧ v.rq = .empty ∧ v.rd ≠ .empty ∧ CurR st v) ∨
  (st.Kind' = kReleasing ∧
    v.phase = .releasing ∧ v.rq ≠ .empty ∧ v.rd = .empty ∧ v.holds = false ∧
    v.obsValid = false ∧ v.pendValid = false)

/-- A record as one of the model's response slots holds it, seen by a core
with owner id `me`. Records the protocol writes have version at least 1. -/
def RecR (me : w64) (present : Bool) (x : Rec) (mine : Bool) (fence ver : Nat) (rel : Bool)
    (writer : Nat) : Prop :=
  if present then
    mine = decide (x.Owner' = me) ∧ fence = x.Fence'.toNat ∧ ver = x.Version'.toNat ∧
      rel = x.Released' ∧ writer = x.Writer'.toNat ∧ 1 ≤ x.Version'.toNat
  else ver = 0 ∧ rel = true

/-- The model's response slots hold what the event carries. -/
def E (me : w64) (ev : Ev) (v : View) : Prop :=
  (ev.Kind' = evReadDone →
    v.rd = .answered ∧ RecR me ev.Present' ev.Rec' v.rdMine v.rdFence v.rdVer v.rdRel v.rdWriter) ∧
  (ev.Kind' = evReadFailed → v.rd ≠ .empty) ∧
  (ev.Kind' = evCasOk → v.rq = .answered ∧ v.rsOk = true) ∧
  (ev.Kind' = evCasConflict →
    v.rq = .answered ∧ v.rsOk = false ∧
      RecR me ev.Present' ev.Rec' v.rsMine v.rsFence v.rsVer v.rsRel v.rsWriter)

/-- The model session sent what the core's command asks for, at time `now`. -/
def CmdR (cmd : Cmd) (v : View) (now : Nat) : Prop :=
  (cmd.Kind' = cRead → v.rd = .inflight ∧ v.rdSend = now) ∧
  (cmd.Kind' = cCas →
    v.rq = .inflight ∧ v.rqExpect = verN cmd.HasExpect' cmd.Expect' ∧
      v.rqFence = cmd.New'.Fence'.toNat ∧ v.rqNonce = cmd.New'.Writer'.toNat ∧ v.rqSend = now) ∧
  (cmd.Kind' = cAcquired → v.holds = true ∧ v.myFence = cmd.Fence'.toNat) ∧
  (cmd.Kind' = cNotAcquired ∨ cmd.Kind' = cLost ∨ cmd.Kind' = cReleased ∨
    cmd.Kind' = cNotReleased ∨ cmd.Kind' = cExpired → v.phase = .idle)

/-- The protocol configuration the Go core implements: every design flag
on, the model's waiter timeout equal to the configured lease, and the model's
version bound out of reach of a word. -/
structure Good (th : VT) (cfg : Cfg) : Prop where
  waitFromReceive : th.waitFromReceive = true
  stampAtSend : th.stampAtSend = true
  resolveByWriter : th.resolveByWriter = true
  checkWriter : th.checkWriterOnConflict = true
  checkFence : th.checkFence = true
  waitMin : th.waitMin = cfg.Lease'.toNat
  maxVer : 2 ^ 64 < th.maxVer

/-! ### Introduction rules, one per core state kind and command kind -/

section
variable {st : St} {v : View}

theorem R_idle (hk : st.Kind' = kIdle) (h : v.phase = .idle ∧ v.rq = .empty ∧ v.rd = .empty ∧
    v.obsValid = false ∧ v.pendValid = false ∧ v.holds = false) : R st v :=
  Or.inl ⟨hk, h⟩

theorem R_reading (hk : st.Kind' = kReading) (h : v.phase = .reading ∧ v.rq = .empty ∧
    v.rd ≠ .empty ∧ ObsR st.HasPrev' st.Prev' v ∧ PendR st.HasPending' st.Pending' v ∧
    v.holds = false) : R st v :=
  Or.inr (Or.inl ⟨hk, h⟩)

theorem R_waiting (hk : st.Kind' = kWaiting) (h : v.phase = .waiting ∧ v.rq = .empty ∧
    v.rd = .empty ∧ ObsR true st.Prev' v ∧ PendR st.HasPending' st.Pending' v ∧
    v.holds = false) : R st v :=
  Or.inr (Or.inr (Or.inl ⟨hk, h⟩))

theorem R_writing (hk : st.Kind' = kWriting) (h : v.phase = .acquiring ∧ v.rq ≠ .empty ∧
    v.rd = .empty ∧ v.rqExpect + 1 = st.Fence'.toNat ∧ v.rqFence = st.Fence'.toNat ∧ CurR st v ∧
    v.obsValid = false ∧ PendR st.HasPending' st.Pending' v ∧ v.holds = false) : R st v :=
  Or.inr (Or.inr (Or.inr (Or.inl ⟨hk, h⟩)))

theorem R_resolving (hk : st.Kind' = kResolving) (h : v.phase = .acquiring ∧ v.rq = .empty ∧
    v.rd ≠ .empty ∧ v.rqFence = st.Fence'.toNat ∧ CurR st v ∧ v.obsValid = false ∧
    PendR st.HasPending' st.Pending' v ∧ v.holds = false) : R st v :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hk, h⟩))))

theorem R_holding (hk : st.Kind' = kHolding)
    (h : HeldR st v ∧ v.rq = .empty ∧ v.rd = .empty) : R st v :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hk, h⟩)))))

theorem R_renewing (hk : st.Kind' = kRenewing) (h : HeldR st v ∧ v.rq ≠ .empty ∧ v.rd = .empty ∧
    v.rqExpect = st.Version'.toNat ∧ CurR st v ∧ st.Version'.toNat + 1 < 2 ^ 64) : R st v :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hk, h⟩))))))

theorem R_renewResolving (hk : st.Kind' = kRenewResolving)
    (h : HeldR st v ∧ v.rq = .empty ∧ v.rd ≠ .empty ∧ CurR st v) : R st v :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hk, h⟩)))))))

theorem R_releasing (hk : st.Kind' = kReleasing) (h : v.phase = .releasing ∧ v.rq ≠ .empty ∧
    v.rd = .empty ∧ v.holds = false ∧ v.obsValid = false ∧ v.pendValid = false) : R st v :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hk, h⟩)))))))

/-- `R` by the state's kind: what each kind requires. -/
theorem R_cases (h : R st v) :
    (st.Kind' = kIdle ∧ v.phase = .idle ∧ v.rq = .empty ∧ v.rd = .empty ∧ v.obsValid = false ∧
      v.pendValid = false ∧ v.holds = false) ∨
    (st.Kind' = kReading ∧ v.phase = .reading ∧ v.rq = .empty ∧ v.rd ≠ .empty ∧
      ObsR st.HasPrev' st.Prev' v ∧ PendR st.HasPending' st.Pending' v ∧ v.holds = false) ∨
    (st.Kind' = kWaiting ∧ v.phase = .waiting ∧ v.rq = .empty ∧ v.rd = .empty ∧
      ObsR true st.Prev' v ∧ PendR st.HasPending' st.Pending' v ∧ v.holds = false) ∨
    (st.Kind' = kWriting ∧ v.phase = .acquiring ∧ v.rq ≠ .empty ∧ v.rd = .empty ∧
      v.rqExpect + 1 = st.Fence'.toNat ∧ v.rqFence = st.Fence'.toNat ∧ CurR st v ∧
      v.obsValid = false ∧ PendR st.HasPending' st.Pending' v ∧ v.holds = false) ∨
    (st.Kind' = kResolving ∧ v.phase = .acquiring ∧ v.rq = .empty ∧ v.rd ≠ .empty ∧
      v.rqFence = st.Fence'.toNat ∧ CurR st v ∧ v.obsValid = false ∧
      PendR st.HasPending' st.Pending' v ∧ v.holds = false) ∨
    (st.Kind' = kHolding ∧ HeldR st v ∧ v.rq = .empty ∧ v.rd = .empty) ∨
    (st.Kind' = kRenewing ∧ HeldR st v ∧ v.rq ≠ .empty ∧ v.rd = .empty ∧
      v.rqExpect = st.Version'.toNat ∧ CurR st v ∧ st.Version'.toNat + 1 < 2 ^ 64) ∨
    (st.Kind' = kRenewResolving ∧ HeldR st v ∧ v.rq = .empty ∧ v.rd ≠ .empty ∧ CurR st v) ∨
    (st.Kind' = kReleasing ∧ v.phase = .releasing ∧ v.rq ≠ .empty ∧ v.rd = .empty ∧
      v.holds = false ∧ v.obsValid = false ∧ v.pendValid = false) := h

end

section
variable {cmd : Cmd} {v : View} {now : Nat}

theorem CmdR_read (hk : cmd.Kind' = cRead) (h1 : v.rd = .inflight) (h2 : v.rdSend = now) :
    CmdR cmd v now := by
  refine ⟨fun _ => ⟨h1, h2⟩, ?_, ?_, ?_⟩ <;> intro h <;> simp_all

theorem CmdR_cas (hk : cmd.Kind' = cCas) (h : v.rq = .inflight ∧
    v.rqExpect = verN cmd.HasExpect' cmd.Expect' ∧ v.rqFence = cmd.New'.Fence'.toNat ∧
    v.rqNonce = cmd.New'.Writer'.toNat ∧ v.rqSend = now) : CmdR cmd v now := by
  refine ⟨?_, fun _ => h, ?_, ?_⟩ <;> intro h <;> simp_all

theorem CmdR_acquired (hk : cmd.Kind' = cAcquired) (h1 : v.holds = true)
    (h2 : v.myFence = cmd.Fence'.toNat) : CmdR cmd v now := by
  refine ⟨?_, ?_, fun _ => ⟨h1, h2⟩, ?_⟩ <;> intro h <;> simp_all

theorem CmdR_idle (hk : cmd.Kind' = cNotAcquired ∨ cmd.Kind' = cLost ∨ cmd.Kind' = cReleased ∨
    cmd.Kind' = cNotReleased ∨ cmd.Kind' = cExpired) (h : v.phase = .idle) : CmdR cmd v now := by
  refine ⟨?_, ?_, ?_, fun _ => h⟩ <;> intro h' <;> rcases hk with hk | hk | hk | hk | hk <;>
    simp_all

theorem CmdR_quiet (hk : cmd.Kind' = cNothing ∨ cmd.Kind' = cSleepUntil) : CmdR cmd v now := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> rcases hk with hk | hk <;> simp_all

end

/-- The refinement postcondition for a core step from model state `s`: some
sequence of session-`c` model actions reaches `s'`, which relates to the
core's new state and carries out its command, at the same model time. -/
def Sim (th : VT) (c : Client) (s : VS) (res : Res) : Prop :=
  ∃ s', Steps th c s s' ∧ R res.S' (view s' c) ∧ CmdR res.C' (view s' c) s'.now ∧ s'.now = s.now

theorem Sim.stutter {th c s} {res : Res} (hR : R res.S' (view s c))
    (hc : CmdR res.C' (view s c) s.now) : Sim th c s res :=
  ⟨s, .refl s, hR, hc, rfl⟩

theorem Sim.single {th c s s'} {res : Res}
    (ha : ClientAct th c s s') (hR : R res.S' (view s' c)) (hc : CmdR res.C' (view s' c) s'.now)
    (hn : s'.now = s.now) : Sim th c s res :=
  ⟨s', .single th c ha, hR, hc, hn⟩

/-- Prefix a model step to a simulation. -/
theorem Sim.cons {th c s s₁} {res : Res}
    (ha : ClientAct th c s s₁) (hn : s₁.now = s.now) (h : Sim th c s₁ res) : Sim th c s res := by
  obtain ⟨s', h1, h2, h3, h4⟩ := h
  exact ⟨s', .head ha h1, h2, h3, h4.trans hn⟩

end DynamoLockRefinement
