/-
Veil side of the refinement: the protocol model's session actions, as Lean
facts about one session's fields.

Every lemma here is about the transition relation `A.ext.tr` that Veil
generates for action `A` of the model (`DynamoLockRefinement/Base.lean` says
how it is instantiated). For each session action there is a lemma `A_sim`:
if the action's guard holds in state `s`, there is a successor `s'` with
`A.ext.tr c th s s'`, and session `c`'s fields in `s'` (its `View`) are given
exactly.

Ported from lease-client's verification/refinement/LockRefinement/Veil.lean.
The fork's model differs in `shareOwner` (which only changes what the store
answers, not a session's own actions) and `checkFence` (a holder's
conflict and resolve checks compare fences only when it is on, so the
heartbeat lemmas take it as a hypothesis).
-/
import DynamoLockRefinement.Base

open Veil DynamoLockProtocol

namespace DynamoLockRefinement

/-! ## One session's fields -/

structure View where
  phase : ph_IndT
  holds : Bool
  stamp : Nat
  myFence : Nat
  myVer : Nat
  obsValid : Bool
  obsVer : Nat
  obsRel : Bool
  obsTime : Nat
  pendValid : Bool
  pendNonce : Nat
  pendSend : Nat
  rq : slot_IndT
  rqKind : wk_IndT
  rqExpect : Nat
  rqFence : Nat
  rqSend : Nat
  rqNonce : Nat
  rsOk : Bool
  rsMine : Bool
  rsFence : Nat
  rsVer : Nat
  rsRel : Bool
  rsWriter : Nat
  rd : slot_IndT
  rdSend : Nat
  rdMine : Bool
  rdFence : Nat
  rdVer : Nat
  rdRel : Bool
  rdWriter : Nat

def view (s : VS) (c : Client) : View where
  phase := s.phase c
  holds := s.holds c
  stamp := s.stamp c
  myFence := s.myFence c
  myVer := s.myVer c
  obsValid := s.obsValid c
  obsVer := s.obsVer c
  obsRel := s.obsRel c
  obsTime := s.obsTime c
  pendValid := s.pendValid c
  pendNonce := s.pendNonce c
  pendSend := s.pendSend c
  rq := s.rq c
  rqKind := s.rqKind c
  rqExpect := s.rqExpect c
  rqFence := s.rqFence c
  rqSend := s.rqSend c
  rqNonce := s.rqNonce c
  rsOk := s.rsOk c
  rsMine := s.rsMine c
  rsFence := s.rsFence c
  rsVer := s.rsVer c
  rsRel := s.rsRel c
  rsWriter := s.rsWriter c
  rd := s.rd c
  rdSend := s.rdSend c
  rdMine := s.rdMine c
  rdFence := s.rdFence c
  rdVer := s.rdVer c
  rdRel := s.rdRel c
  rdWriter := s.rdWriter c

/-! The model's procedures, on a `View`. Each mirrors the Veil procedure of the
same name. -/

namespace View

def clearResp (v : View) : View :=
  { v with
    rsOk := false, rsMine := false, rsFence := 0, rsVer := 0, rsRel := false, rsWriter := 0 }

def clearReq (v : View) : View :=
  { v.clearResp with
    rq := .empty, rqKind := .acq, rqExpect := 0, rqFence := 0, rqSend := 0, rqNonce := 0 }

def clearRead (v : View) : View :=
  { v with
    rd := .empty, rdSend := 0, rdMine := false, rdFence := 0, rdVer := 0, rdRel := false, rdWriter := 0 }

def clearObs (v : View) : View :=
  { v with obsValid := false, obsVer := 0, obsRel := false, obsTime := 0 }

def clearPend (v : View) : View :=
  { v with pendValid := false, pendNonce := 0, pendSend := 0 }

def clearHold (v : View) : View :=
  { v with holds := false, stamp := 0, myFence := 0, myVer := 0 }

def sendRead (v : View) (now : Nat) : View := { v with rd := .inflight, rdSend := now }

def observe (v : View) (ver : Nat) (released : Bool) (t : Nat) : View :=
  { v with
    obsTime := if (v.obsValid = true → ¬ v.obsVer = ver) then t else v.obsTime
    obsValid := true, obsVer := ver, obsRel := released, phase := .waiting }

def becomeHolder (v : View) (fence ver start : Nat) : View :=
  ({ v with holds := true, phase := .holding, myFence := fence, myVer := ver, stamp := start }).clearObs.clearPend

def trackPending (v : View) : View :=
  { v with pendValid := true, pendNonce := v.rqNonce, pendSend := v.rqSend }

/-- The model's `tracked` procedure, as a proposition. -/
def Tracked (v : View) (n : Nat) : Prop :=
  n ≠ 0 ∧ (n = v.rqNonce ∨ (v.pendValid = true ∧ n = v.pendNonce))

/-- The model's `sendTimeOf` procedure, with `resolveByWriter` on. -/
def sendTimeOf (v : View) (n : Nat) : Nat := if n ≠ v.rqNonce then v.pendSend else v.rqSend

end View

/-! ## The client actions used by acquisition -/

section
variable (th : VT) (c : Client)

def StartAcquire (s s' : VS) := startAcquire.ext.tr VT VS Client ph_IndT slot_IndT wk_IndT Fam c th s s'
def RecvAcquireRead (s s' : VS) := recvAcquireRead.ext.tr VT VS Client ph_IndT slot_IndT wk_IndT Fam c th s s'
def RetryRead (s s' : VS) := retryRead.ext.tr VT VS Client ph_IndT slot_IndT wk_IndT Fam c th s s'
def Poll (s s' : VS) := poll.ext.tr VT VS Client ph_IndT slot_IndT wk_IndT Fam c th s s'
def SendAcquire (s s' : VS) := sendAcquire.ext.tr VT VS Client ph_IndT slot_IndT wk_IndT Fam c th s s'
def RecvAcquire (s s' : VS) := recvAcquire.ext.tr VT VS Client ph_IndT slot_IndT wk_IndT Fam c th s s'
def AcquireTimeout (s s' : VS) := acquireTimeout.ext.tr VT VS Client ph_IndT slot_IndT wk_IndT Fam c th s s'
def RecvAcquireResolve (s s' : VS) := recvAcquireResolve.ext.tr VT VS Client ph_IndT slot_IndT wk_IndT Fam c th s s'
def GiveUp (s s' : VS) := giveUp.ext.tr VT VS Client ph_IndT slot_IndT wk_IndT Fam c th s s'
def SendHeartbeat (s s' : VS) := sendHeartbeat.ext.tr VT VS Client ph_IndT slot_IndT wk_IndT Fam c th s s'
def RecvHeartbeat (s s' : VS) := recvHeartbeat.ext.tr VT VS Client ph_IndT slot_IndT wk_IndT Fam c th s s'
def HeartbeatTimeout (s s' : VS) := heartbeatTimeout.ext.tr VT VS Client ph_IndT slot_IndT wk_IndT Fam c th s s'
def RecvHeartbeatResolve (s s' : VS) :=
  recvHeartbeatResolve.ext.tr VT VS Client ph_IndT slot_IndT wk_IndT Fam c th s s'
def SendRelease (s s' : VS) := sendRelease.ext.tr VT VS Client ph_IndT slot_IndT wk_IndT Fam c th s s'
def FinishRelease (s s' : VS) := finishRelease.ext.tr VT VS Client ph_IndT slot_IndT wk_IndT Fam c th s s'
def Crash (s s' : VS) := crash.ext.tr VT VS Client ph_IndT slot_IndT wk_IndT Fam c th s s'

/-- One step of client `c` in the Veil model: any of its actions. The core
takes `crash` when it abandons a session without writing (`NotReleased`):
the client forgets the lock, and its outstanding heartbeat may still land. -/
def ClientAct (s s' : VS) : Prop :=
  StartAcquire th c s s' ∨ RecvAcquireRead th c s s' ∨ RetryRead th c s s' ∨ Poll th c s s' ∨
  SendAcquire th c s s' ∨ RecvAcquire th c s s' ∨ AcquireTimeout th c s s' ∨
  RecvAcquireResolve th c s s' ∨ GiveUp th c s s' ∨ SendHeartbeat th c s s' ∨
  RecvHeartbeat th c s s' ∨ HeartbeatTimeout th c s s' ∨ RecvHeartbeatResolve th c s s' ∨
  SendRelease th c s s' ∨ FinishRelease th c s s' ∨ Crash th c s s'

/-- Zero or more steps of session `c`. (The Veil workspace has no Mathlib,
so this is the reflexive-transitive closure written out.) -/
inductive Steps : VS → VS → Prop
  | refl (s : VS) : Steps s s
  | head {s s₁ s₂ : VS} : ClientAct th c s s₁ → Steps s₁ s₂ → Steps s s₂

theorem Steps.single {s s' : VS} (h : ClientAct th c s s') : Steps th c s s' :=
  .head h (.refl s')

theorem Steps.tail {s s₁ s₂ : VS} (h : Steps th c s s₁) (h' : ClientAct th c s₁ s₂) :
    Steps th c s s₂ := by
  induction h with
  | refl => exact .single th c h'
  | head ha _ ih => exact .head ha (ih h')

theorem Steps.trans {s s₁ s₂ : VS} (h : Steps th c s s₁) (h' : Steps th c s₁ s₂) :
    Steps th c s s₂ := by
  induction h with
  | refl => exact h'
  | head ha _ ih => exact .head ha (ih h')

theorem ClientAct.ofStartAcquire {s s' : VS} (h : StartAcquire th c s s') : ClientAct th c s s' := by
  unfold ClientAct; simp only [h, true_or, or_true]
theorem ClientAct.ofRecvAcquireRead {s s' : VS} (h : RecvAcquireRead th c s s') : ClientAct th c s s' := by
  unfold ClientAct; simp only [h, true_or, or_true]
theorem ClientAct.ofRetryRead {s s' : VS} (h : RetryRead th c s s') : ClientAct th c s s' := by
  unfold ClientAct; simp only [h, true_or, or_true]
theorem ClientAct.ofPoll {s s' : VS} (h : Poll th c s s') : ClientAct th c s s' := by
  unfold ClientAct; simp only [h, true_or, or_true]
theorem ClientAct.ofSendAcquire {s s' : VS} (h : SendAcquire th c s s') : ClientAct th c s s' := by
  unfold ClientAct; simp only [h, true_or, or_true]
theorem ClientAct.ofRecvAcquire {s s' : VS} (h : RecvAcquire th c s s') : ClientAct th c s s' := by
  unfold ClientAct; simp only [h, true_or, or_true]
theorem ClientAct.ofAcquireTimeout {s s' : VS} (h : AcquireTimeout th c s s') : ClientAct th c s s' := by
  unfold ClientAct; simp only [h, true_or, or_true]
theorem ClientAct.ofRecvAcquireResolve {s s' : VS} (h : RecvAcquireResolve th c s s') : ClientAct th c s s' := by
  unfold ClientAct; simp only [h, true_or, or_true]
theorem ClientAct.ofGiveUp {s s' : VS} (h : GiveUp th c s s') : ClientAct th c s s' := by
  unfold ClientAct; simp only [h, true_or, or_true]
theorem ClientAct.ofSendHeartbeat {s s' : VS} (h : SendHeartbeat th c s s') : ClientAct th c s s' := by
  unfold ClientAct; simp only [h, true_or, or_true]
theorem ClientAct.ofRecvHeartbeat {s s' : VS} (h : RecvHeartbeat th c s s') : ClientAct th c s s' := by
  unfold ClientAct; simp only [h, true_or, or_true]
theorem ClientAct.ofHeartbeatTimeout {s s' : VS} (h : HeartbeatTimeout th c s s') : ClientAct th c s s' := by
  unfold ClientAct; simp only [h, true_or, or_true]
theorem ClientAct.ofRecvHeartbeatResolve {s s' : VS} (h : RecvHeartbeatResolve th c s s') : ClientAct th c s s' := by
  unfold ClientAct; simp only [h, true_or, or_true]
theorem ClientAct.ofSendRelease {s s' : VS} (h : SendRelease th c s s') : ClientAct th c s s' := by
  unfold ClientAct; simp only [h, true_or, or_true]
theorem ClientAct.ofFinishRelease {s s' : VS} (h : FinishRelease th c s s') : ClientAct th c s s' := by
  unfold ClientAct; simp only [h, true_or, or_true]
theorem ClientAct.ofCrash {s s' : VS} (h : Crash th c s s') : ClientAct th c s s' := by
  unfold ClientAct; simp only [h, true_or, or_true]

end

/-- Client actions never move the clock. -/
abbrev Frame (s s' : VS) : Prop := s'.now = s.now

/-- Computes the client's post-state view and closes the goal. -/
macro "vpost" : tactic => `(tactic|
  (simp [view, Frame, View.clearResp, View.clearReq, View.clearRead, View.clearObs, View.clearPend,
      View.sendRead, View.observe, View.becomeHolder, View.trackPending, View.sendTimeOf,
      View.clearHold] at * <;>
    (try vsimp) <;> (try simp_all) <;>
    (try (split <;> first | rfl | (exfalso; simp_all)))))

set_option hygiene false in
/-- Proves `∃ s', ClientAct th c s s' ∧ post` for an action with transition
`D` (unfolding to `tr`): first that a successor exists, then, by inverting the
transition, what the successor is. `inj` injects `D` into `ClientAct`. -/
macro "vact" D:ident tr:ident inj:ident : tactic => `(tactic| (
  have ⟨s', hs'⟩ : ∃ s', $D th c s s' := by
    unfold $D:ident $tr:ident; vsimp; (try simp [*])
    all_goals (try split_ifs) <;> exact ⟨_, rfl⟩
  refine ⟨s', $inj:ident th c hs', ?_⟩
  unfold $D:ident $tr:ident at hs'; vsimp
  repeat (obtain ⟨_, hs'⟩ := hs')
  all_goals ((try split_ifs at hs') <;> (try subst hs') <;> vpost)))

/-! ## Action lemmas -/

section
variable {th : VT} {c : Client} {s : VS}

theorem startAcquire_sim (h1 : s.phase c = .idle) (h2 : s.rq c = .empty) (h3 : s.rd c = .empty) :
    ∃ s', ClientAct th c s s' ∧ view s' c = (({ view s c with phase := .reading }).sendRead s.now) ∧
      Frame s s' ∧ s'.nonceCtr = s.nonceCtr := by
  vact StartAcquire startAcquire.ext.tr ClientAct.ofStartAcquire

set_option maxHeartbeats 1000000 in
theorem recvAcquireRead_sim (hw : th.waitFromReceive = true)
    (h1 : s.phase c = .reading) (h2 : s.rd c = .answered)
    (h3 : ¬ (s.rdMine c = true ∧ s.rdRel c = false ∧ s.pendValid c = true ∧
      s.rdWriter c = s.pendNonce c ∧ s.rdWriter c ≠ 0)) :
    ∃ s', ClientAct th c s s' ∧
      view s' c = ((view s c).observe (s.rdVer c) (s.rdRel c) s.now).clearRead ∧
      Frame s s' ∧ s'.nonceCtr = s.nonceCtr := by
  vact RecvAcquireRead recvAcquireRead.ext.tr ClientAct.ofRecvAcquireRead

set_option maxHeartbeats 1000000 in
theorem recvAcquireRead_own_sim
    (h1 : s.phase c = .reading) (h2 : s.rd c = .answered)
    (h3 : s.rdMine c = true) (h4 : s.rdRel c = false) (h5 : s.pendValid c = true)
    (h6 : s.rdWriter c = s.pendNonce c) (h7 : s.rdWriter c ≠ 0) :
    ∃ s', ClientAct th c s s' ∧
      view s' c = ((view s c).becomeHolder (s.rdFence c) (s.rdVer c) (s.pendSend c)).clearRead ∧
      Frame s s' ∧ s'.nonceCtr = s.nonceCtr := by
  vact RecvAcquireRead recvAcquireRead.ext.tr ClientAct.ofRecvAcquireRead

theorem retryRead_sim
    (h1 : s.phase c = .reading ∨ ((s.phase c = .acquiring ∨ s.phase c = .holding) ∧ s.rq c = .empty))
    (h2 : s.rd c ≠ .empty) :
    ∃ s', ClientAct th c s s' ∧ view s' c = ((view s c).clearRead.sendRead s.now) ∧
      Frame s s' ∧ s'.nonceCtr = s.nonceCtr := by
  vact RetryRead retryRead.ext.tr ClientAct.ofRetryRead

theorem poll_sim (h1 : s.phase c = .waiting) (h2 : s.rd c = .empty) (h3 : s.rq c = .empty) :
    ∃ s', ClientAct th c s s' ∧ view s' c = (({ view s c with phase := .reading }).sendRead s.now) ∧
      Frame s s' ∧ s'.nonceCtr = s.nonceCtr := by
  vact Poll poll.ext.tr ClientAct.ofPoll

theorem sendAcquire_sim (h1 : s.phase c = .waiting) (h2 : s.rq c = .empty) (h3 : s.rd c = .empty)
    (h4 : s.obsValid c = true) (h5 : s.obsRel c = true ∨ s.obsTime c + th.waitMin ≤ s.now)
    (h6 : s.obsVer c < th.maxVer) :
    ∃ s', ClientAct th c s s' ∧
      view s' c = ({ view s c with
          phase := .acquiring, rq := .inflight, rqKind := .acq, rqExpect := s.obsVer c
          rqFence := s.obsVer c + 1, rqSend := s.now, rqNonce := s.nonceCtr }).clearObs ∧
      Frame s s' ∧ s'.nonceCtr = s.nonceCtr + 1 := by
  vact SendAcquire sendAcquire.ext.tr ClientAct.ofSendAcquire

theorem giveUp_sim
    (h1 : s.phase c = .reading ∨ s.phase c = .waiting ∨ s.phase c = .acquiring) :
    ∃ s', ClientAct th c s s' ∧
      view s' c = { (view s c).clearReq.clearRead.clearObs.clearPend with phase := .idle } ∧
      Frame s s' ∧ s'.nonceCtr = s.nonceCtr := by
  vact GiveUp giveUp.ext.tr ClientAct.ofGiveUp

theorem recvAcquire_ok_sim (hs : th.stampAtSend = true)
    (h1 : s.phase c = .acquiring) (h2 : s.rq c = .answered) (h3 : s.rsOk c = true) :
    ∃ s', ClientAct th c s s' ∧
      view s' c = ((view s c).becomeHolder (s.rqFence c) (s.rqExpect c + 1) (s.rqSend c)).clearReq ∧
      Frame s s' ∧ s'.nonceCtr = s.nonceCtr := by
  vact RecvAcquire recvAcquire.ext.tr ClientAct.ofRecvAcquire

set_option maxHeartbeats 1000000 in
theorem recvAcquire_own_sim (hc : th.checkWriterOnConflict = true) (hr : th.resolveByWriter = true)
    (h1 : s.phase c = .acquiring) (h2 : s.rq c = .answered) (h3 : s.rsOk c = false)
    (h4 : s.rsMine c = true) (h5 : s.rsRel c = false)
    (h6 : (view s c).Tracked (s.rsWriter c)) :
    ∃ s', ClientAct th c s s' ∧
      view s' c = ((view s c).becomeHolder (s.rsFence c) (s.rsVer c)
        ((view s c).sendTimeOf (s.rsWriter c))).clearReq ∧
      Frame s s' ∧ s'.nonceCtr = s.nonceCtr := by
  simp only [View.Tracked, view] at h6
  vact RecvAcquire recvAcquire.ext.tr ClientAct.ofRecvAcquire

set_option maxHeartbeats 1000000 in
theorem recvAcquire_lost_sim (hc : th.checkWriterOnConflict = true)
    (h1 : s.phase c = .acquiring) (h2 : s.rq c = .answered) (h3 : s.rsOk c = false)
    (h4 : ¬ (s.rsMine c = true ∧ s.rsRel c = false ∧ (view s c).Tracked (s.rsWriter c))) :
    ∃ s', ClientAct th c s s' ∧
      view s' c = ((view s c).observe (s.rsVer c) (s.rsRel c) s.now).clearReq ∧
      Frame s s' ∧ s'.nonceCtr = s.nonceCtr := by
  simp only [View.Tracked, view] at h4
  vact RecvAcquire recvAcquire.ext.tr ClientAct.ofRecvAcquire

theorem acquireTimeout_sim (h1 : s.phase c = .acquiring) (h2 : s.rq c ≠ .empty) (h3 : s.rd c = .empty) :
    ∃ s', ClientAct th c s s' ∧
      view s' c = ({ (view s c).clearResp with rq := .empty }).sendRead s.now ∧
      Frame s s' ∧ s'.nonceCtr = s.nonceCtr := by
  vact AcquireTimeout acquireTimeout.ext.tr ClientAct.ofAcquireTimeout

set_option maxHeartbeats 1000000 in
theorem recvAcquireResolve_own_sim (hr : th.resolveByWriter = true)
    (h1 : s.phase c = .acquiring) (h2 : s.rq c = .empty) (h3 : s.rd c = .answered)
    (h4 : s.rdMine c = true) (h5 : s.rdRel c = false) (h6 : (view s c).Tracked (s.rdWriter c)) :
    ∃ s', ClientAct th c s s' ∧
      view s' c = (((view s c).becomeHolder (s.rdFence c) (s.rdVer c)
        ((view s c).sendTimeOf (s.rdWriter c))).clearRead).clearReq ∧
      Frame s s' ∧ s'.nonceCtr = s.nonceCtr := by
  simp only [View.Tracked, view] at h6
  vact RecvAcquireResolve recvAcquireResolve.ext.tr ClientAct.ofRecvAcquireResolve

set_option maxHeartbeats 1000000 in
theorem recvAcquireResolve_lost_sim (hw : th.waitFromReceive = true)
    (h1 : s.phase c = .acquiring) (h2 : s.rq c = .empty) (h3 : s.rd c = .answered)
    (h4 : ¬ (s.rdMine c = true ∧ s.rdRel c = false ∧ (view s c).Tracked (s.rdWriter c))) :
    ∃ s', ClientAct th c s s' ∧
      view s' c = ((((view s c).trackPending.clearObs).observe (s.rdVer c) (s.rdRel c) s.now).clearRead).clearReq ∧
      Frame s s' ∧ s'.nonceCtr = s.nonceCtr := by
  simp only [View.Tracked, view] at h4
  vact RecvAcquireResolve recvAcquireResolve.ext.tr ClientAct.ofRecvAcquireResolve

theorem sendHeartbeat_sim (h1 : s.phase c = .holding) (h2 : s.rq c = .empty) (h3 : s.rd c = .empty)
    (h4 : s.myVer c < th.maxVer) :
    ∃ s', ClientAct th c s s' ∧
      view s' c = { view s c with
          rq := .inflight, rqKind := .hb, rqExpect := s.myVer c, rqFence := s.myFence c
          rqSend := s.now, rqNonce := s.nonceCtr } ∧
      Frame s s' ∧ s'.nonceCtr = s.nonceCtr + 1 := by
  vact SendHeartbeat sendHeartbeat.ext.tr ClientAct.ofSendHeartbeat

theorem recvHeartbeat_ok_sim (hs : th.stampAtSend = true)
    (h1 : s.phase c = .holding) (h2 : s.rq c = .answered) (h3 : s.rsOk c = true) :
    ∃ s', ClientAct th c s s' ∧
      view s' c = ({ view s c with myVer := s.rqExpect c + 1, stamp := s.rqSend c }).clearReq ∧
      Frame s s' ∧ s'.nonceCtr = s.nonceCtr := by
  vact RecvHeartbeat recvHeartbeat.ext.tr ClientAct.ofRecvHeartbeat

set_option maxHeartbeats 1000000 in
theorem recvHeartbeat_own_sim (hf : th.checkFence = true) (hc : th.checkWriterOnConflict = true) (hr : th.resolveByWriter = true)
    (h1 : s.phase c = .holding) (h2 : s.rq c = .answered) (h3 : s.rsOk c = false)
    (h4 : s.rsMine c = true) (h5 : s.rsFence c = s.myFence c) (h6 : s.rsRel c = false)
    (h7 : (view s c).Tracked (s.rsWriter c)) :
    ∃ s', ClientAct th c s s' ∧
      view s' c = (({ view s c with
          myVer := s.rsVer c, stamp := (view s c).sendTimeOf (s.rsWriter c) }).clearPend).clearReq ∧
      Frame s s' ∧ s'.nonceCtr = s.nonceCtr := by
  simp only [View.Tracked, view] at h7
  vact RecvHeartbeat recvHeartbeat.ext.tr ClientAct.ofRecvHeartbeat

set_option maxHeartbeats 1000000 in
theorem recvHeartbeat_lost_sim (hf : th.checkFence = true) (hc : th.checkWriterOnConflict = true)
    (h1 : s.phase c = .holding) (h2 : s.rq c = .answered) (h3 : s.rsOk c = false)
    (h4 : ¬ (s.rsMine c = true ∧ s.rsFence c = s.myFence c ∧ s.rsRel c = false)) :
    ∃ s', ClientAct th c s s' ∧
      view s' c = ({ (view s c).clearHold.clearObs.clearPend with phase := .idle }).clearReq ∧
      Frame s s' ∧ s'.nonceCtr = s.nonceCtr := by
  vact RecvHeartbeat recvHeartbeat.ext.tr ClientAct.ofRecvHeartbeat

-- A heartbeat conflicts with a record of this session that a write it no
-- longer tracks produced: keep the old lease start and take the new version.
set_option maxHeartbeats 1000000 in
theorem recvHeartbeat_untracked_sim (hf : th.checkFence = true) (hc : th.checkWriterOnConflict = true)
    (h1 : s.phase c = .holding) (h2 : s.rq c = .answered) (h3 : s.rsOk c = false)
    (h4 : s.rsMine c = true) (h5 : s.rsFence c = s.myFence c) (h6 : s.rsRel c = false)
    (h7 : ¬ (view s c).Tracked (s.rsWriter c)) :
    ∃ s', ClientAct th c s s' ∧
      view s' c = ({ view s c with myVer := s.rsVer c }).clearReq ∧
      Frame s s' ∧ s'.nonceCtr = s.nonceCtr := by
  simp only [View.Tracked, view] at h7
  vact RecvHeartbeat recvHeartbeat.ext.tr ClientAct.ofRecvHeartbeat

theorem heartbeatTimeout_sim (h1 : s.phase c = .holding) (h2 : s.rq c ≠ .empty) (h3 : s.rd c = .empty) :
    ∃ s', ClientAct th c s s' ∧
      view s' c = ({ (view s c).clearResp with rq := .empty }).sendRead s.now ∧
      Frame s s' ∧ s'.nonceCtr = s.nonceCtr := by
  vact HeartbeatTimeout heartbeatTimeout.ext.tr ClientAct.ofHeartbeatTimeout

set_option maxHeartbeats 1000000 in
theorem recvHeartbeatResolve_landed_sim (hf : th.checkFence = true) (hr : th.resolveByWriter = true)
    (h1 : s.phase c = .holding) (h2 : s.rq c = .empty) (h3 : s.rd c = .answered)
    (h4 : s.rdMine c = true) (h5 : s.rdFence c = s.myFence c) (h6 : s.rdRel c = false)
    (h7 : s.rdVer c ≠ s.myVer c) (h8 : (view s c).Tracked (s.rdWriter c)) :
    ∃ s', ClientAct th c s s' ∧
      view s' c = ((({ view s c with
          myVer := s.rdVer c, stamp := (view s c).sendTimeOf (s.rdWriter c) }).clearPend).clearRead).clearReq ∧
      Frame s s' ∧ s'.nonceCtr = s.nonceCtr := by
  simp only [View.Tracked, view] at h8
  vact RecvHeartbeatResolve recvHeartbeatResolve.ext.tr ClientAct.ofRecvHeartbeatResolve

set_option maxHeartbeats 1000000 in
theorem recvHeartbeatResolve_pending_sim (hf : th.checkFence = true)
    (h1 : s.phase c = .holding) (h2 : s.rq c = .empty) (h3 : s.rd c = .answered)
    (h4 : s.rdMine c = true) (h5 : s.rdFence c = s.myFence c) (h6 : s.rdRel c = false)
    (h7 : s.rdVer c = s.myVer c) :
    ∃ s', ClientAct th c s s' ∧
      view s' c = ((view s c).trackPending.clearRead).clearReq ∧
      Frame s s' ∧ s'.nonceCtr = s.nonceCtr := by
  vact RecvHeartbeatResolve recvHeartbeatResolve.ext.tr ClientAct.ofRecvHeartbeatResolve

set_option maxHeartbeats 1000000 in
theorem recvHeartbeatResolve_untracked_sim (hf : th.checkFence = true)
    (h1 : s.phase c = .holding) (h2 : s.rq c = .empty) (h3 : s.rd c = .answered)
    (h4 : s.rdMine c = true) (h5 : s.rdFence c = s.myFence c) (h6 : s.rdRel c = false)
    (h7 : s.rdVer c ≠ s.myVer c) (h8 : ¬ (view s c).Tracked (s.rdWriter c)) :
    ∃ s', ClientAct th c s s' ∧
      view s' c = (({ view s c with myVer := s.rdVer c }).clearRead).clearReq ∧
      Frame s s' ∧ s'.nonceCtr = s.nonceCtr := by
  simp only [View.Tracked, view] at h8
  vact RecvHeartbeatResolve recvHeartbeatResolve.ext.tr ClientAct.ofRecvHeartbeatResolve

set_option maxHeartbeats 1000000 in
theorem recvHeartbeatResolve_lost_sim (hf : th.checkFence = true)
    (h1 : s.phase c = .holding) (h2 : s.rq c = .empty) (h3 : s.rd c = .answered)
    (h4 : ¬ (s.rdMine c = true ∧ s.rdFence c = s.myFence c ∧ s.rdRel c = false)) :
    ∃ s', ClientAct th c s s' ∧
      view s' c = (({ (view s c).clearHold.clearObs.clearPend with phase := .idle }).clearRead).clearReq ∧
      Frame s s' ∧ s'.nonceCtr = s.nonceCtr := by
  vact RecvHeartbeatResolve recvHeartbeatResolve.ext.tr ClientAct.ofRecvHeartbeatResolve

theorem sendRelease_sim (h1 : s.phase c = .holding) (h2 : s.rq c = .empty) (h3 : s.rd c = .empty)
    (h4 : s.myVer c < th.maxVer) :
    ∃ s', ClientAct th c s s' ∧
      view s' c = ({ (({ view s c with
          rq := .inflight, rqKind := .rel, rqExpect := s.myVer c, rqFence := s.myFence c
          rqSend := s.now, rqNonce := s.nonceCtr }).clearHold).clearPend with phase := .releasing }) ∧
      Frame s s' ∧ s'.nonceCtr = s.nonceCtr + 1 := by
  vact SendRelease sendRelease.ext.tr ClientAct.ofSendRelease

theorem finishRelease_sim (h1 : s.phase c = .releasing) (h2 : s.rq c ≠ .empty) :
    ∃ s', ClientAct th c s s' ∧
      view s' c = { (view s c).clearReq with phase := .idle } ∧
      Frame s s' ∧ s'.nonceCtr = s.nonceCtr := by
  vact FinishRelease finishRelease.ext.tr ClientAct.ofFinishRelease

theorem crash_sim (h1 : s.phase c ≠ .idle) :
    ∃ s', ClientAct th c s s' ∧
      view s' c = { (view s c).clearReq.clearRead.clearObs.clearHold.clearPend with phase := .idle } ∧
      Frame s s' ∧ s'.nonceCtr = s.nonceCtr := by
  vact Crash crash.ext.tr ClientAct.ofCrash

end

end DynamoLockRefinement
