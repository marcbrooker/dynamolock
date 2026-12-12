/-
Properties of the core, proved about its model (`DynamoLock/Model.lean`).
`DynamoLock/Proof/Core.lean` shows each Go function returns its model, so
each property holds of the Go code.

* `holdWindow_spec`: `HoldWindow` returns exactly the largest hold window
  the spec's inequality allows (spec 3.2), computed without wrapping.
* `heartbeatFits_spec`: `HeartbeatFits` is exactly the configuration rule
  of spec section 4.
* `conditionHolds_spec`: `ConditionHolds` is the store's condition (1.3).
* `step_*` (`DynamoLock/Proof/Step.lean`): one step's guarantees.
-/
module

public import DynamoLock.Model

@[expose] public section

noncomputable section

set_option linter.deprecated false

namespace Perennial
namespace DynamoLock.M

variable [GooseExts]

/-! ### Words as naturals -/

theorem toNat_mul_lt (a b : w64) (h : a.toNat * b.toNat < 2 ^ 64) :
    (a * b).toNat = a.toNat * b.toNat := by
  rw [BitVec.toNat_mul]; exact Nat.mod_eq_of_lt h

theorem toNat_sub_le (a b : w64) (h : b.toNat ≤ a.toNat) : (a - b).toNat = a.toNat - b.toNat := by
  rw [BitVec.toNat_sub]; omega

theorem toNat_add_lt (a b : w64) (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt h

theorem toNat_million : (million).toNat = 1000000 := by simp [million]

/-! ### The hold window -/

/-- The spec's inequality (3.2) multiplied out by `(1 - ρ)(1 + ρ) 10^12`,
for `ρ = ppm / 10^6`: `(h + 1) / (1 - ρ) + δ ≤ (L - 1) / (1 + ρ)`. -/
def HoldOk (h lease pause ppm : Nat) : Prop :=
  (h + 1) * (1000000 + ppm) * 1000000 + pause * ((1000000 - ppm) * (1000000 + ppm)) ≤
    (lease - 1) * (1000000 - ppm) * 1000000

/-- The arguments `HoldWindow` accepts: `ρ < 1`, `0 < L ≤ 1 h` in ms, `δ ≤ L`. -/
def HoldArgs (lease pause ppm : Nat) : Prop :=
  ppm < 1000000 ∧ 0 < lease ∧ lease ≤ 3600000 ∧ pause ≤ lease

/-- `HoldWindow(L, δ, ppm)` succeeds exactly when its arguments are accepted
and some hold window satisfies the inequality, and then returns the largest
one. -/
theorem holdWindow_spec (lease pause ppm : w64) :
    ((holdWindow lease pause ppm).2 = true ↔
      HoldArgs lease.toNat pause.toNat ppm.toNat ∧ HoldOk 0 lease.toNat pause.toNat ppm.toNat) ∧
    ((holdWindow lease pause ppm).2 = true →
      HoldOk (holdWindow lease pause ppm).1.toNat lease.toNat pause.toNat ppm.toNat ∧
      ¬HoldOk ((holdWindow lease pause ppm).1.toNat + 1) lease.toNat pause.toNat ppm.toNat) := by
  unfold holdWindow HoldArgs HoldOk
  have hm := toNat_million
  have hmax : (maxLeaseMs).toNat = 3600000 := by simp [maxLeaseMs]
  by_cases hg : uint.Z million ≤ uint.Z ppm ∨ lease = 0 ∨ uint.Z maxLeaseMs < uint.Z lease ∨
      uint.Z lease < uint.Z pause
  · rw [if_pos hg]
    have : lease = 0 ↔ lease.toNat = 0 := by
      constructor
      · rintro rfl; rfl
      · intro h; exact BitVec.eq_of_toNat_eq (by simpa using h)
    rw [this] at hg
    simp only [uint.Z, hm, hmax, Int.ofNat_le, Int.ofNat_lt] at hg
    simp only [Bool.false_eq_true, false_iff, false_implies, and_true, not_and]
    intro ⟨h1, h2, h3, h4⟩
    omega
  rw [if_neg hg]
  simp only [uint.Z, not_or, Int.ofNat_lt, Int.ofNat_le] at hg
  obtain ⟨hp, hl0, hl, hpl⟩ := hg
  rw [hm] at hp
  rw [hmax] at hl
  have hl0' : lease.toNat ≠ 0 := fun h => hl0 (BitVec.eq_of_toNat_eq (by simpa using h))
  -- The products fit in 64 bits.
  have hA := Nat.mul_le_mul (show lease.toNat - 1 ≤ 3600000 by omega)
    (show 1000000 - ppm.toNat ≤ 1000000 by omega)
  have hB := Nat.mul_le_mul (show 1000000 - ppm.toNat ≤ 1000000 by omega)
    (show 1000000 + ppm.toNat ≤ 2000000 by omega)
  have hBC := Nat.mul_le_mul (show pause.toNat ≤ 3600000 by omega)
    (show (1000000 - ppm.toNat) * (1000000 + ppm.toNat) ≤ 1000000 * 2000000 from hB)
  have e1 : (lease - 1).toNat = lease.toNat - 1 := toNat_sub_le _ _ (by simp; omega)
  have e2 : (million - ppm).toNat = 1000000 - ppm.toNat := toNat_sub_le _ _ (by omega)
  have e3 : (million + ppm).toNat = 1000000 + ppm.toNat := toNat_add_lt _ _ (by omega)
  have e4 : ((lease - 1) * (million - ppm)).toNat = (lease.toNat - 1) * (1000000 - ppm.toNat) := by
    rw [toNat_mul_lt, e1, e2] <;> rw [e1, e2]; omega
  have eBudget : ((lease - 1) * (million - ppm) * million).toNat =
      (lease.toNat - 1) * (1000000 - ppm.toNat) * 1000000 := by
    rw [toNat_mul_lt, e4, hm] <;> rw [e4, hm]; omega
  have eBC : ((million - ppm) * (million + ppm)).toNat =
      (1000000 - ppm.toNat) * (1000000 + ppm.toNat) := by
    rw [toNat_mul_lt, e2, e3] <;> rw [e2, e3]; omega
  have eCost : (pause * ((million - ppm) * (million + ppm))).toNat =
      pause.toNat * ((1000000 - ppm.toNat) * (1000000 + ppm.toNat)) := by
    rw [toNat_mul_lt, eBC] <;> rw [eBC]; omega
  have eD : ((million + ppm) * million).toNat = (1000000 + ppm.toNat) * 1000000 := by
    rw [toNat_mul_lt, e3, hm] <;> rw [e3, hm]; omega
  obtain ⟨budget, hBud⟩ : ∃ x, x = (lease.toNat - 1) * (1000000 - ppm.toNat) * 1000000 := ⟨_, rfl⟩
  obtain ⟨cost, hCost⟩ : ∃ x, x = pause.toNat * ((1000000 - ppm.toNat) * (1000000 + ppm.toNat)) :=
    ⟨_, rfl⟩
  obtain ⟨D, hDd⟩ : ∃ x, x = (1000000 + ppm.toNat) * 1000000 := ⟨_, rfl⟩
  rw [← hBud] at eBudget
  rw [← hCost] at eCost
  rw [← hDd] at eD
  have hD : 0 < D := by rw [hDd]; exact Nat.mul_pos (by omega) (by omega)
  -- `(h + 1) * (M + r) * M = (h + 1) * D`
  have assoc : ∀ h : Nat, (h + 1) * (1000000 + ppm.toNat) * 1000000 = (h + 1) * D := by
    intro h; rw [hDd, Nat.mul_assoc]
  simp only [assoc, ← hBud, ← hCost]
  by_cases hc : uint.Z ((lease - 1) * (million - ppm) * million) <
      uint.Z (pause * ((million - ppm) * (million + ppm)))
  · rw [if_pos hc]
    simp only [uint.Z, eBudget, eCost, Int.ofNat_lt] at hc
    simp only [Bool.false_eq_true, false_iff, false_implies, and_true, not_and]
    intro _; omega
  rw [if_neg hc]
  simp only [uint.Z, eBudget, eCost, Int.not_lt, Int.ofNat_le] at hc
  have eX : ((lease - 1) * (million - ppm) * million - pause * ((million - ppm) * (million + ppm))).toNat
      = budget - cost := by rw [toNat_sub_le _ _ (by rw [eBudget, eCost]; exact hc), eBudget, eCost]
  have eN : (((lease - 1) * (million - ppm) * million - pause * ((million - ppm) * (million + ppm))) /
      ((million + ppm) * million)).toNat = (budget - cost) / D := by
    rw [BitVec.toNat_udiv, eX, eD]
  have hdm := Nat.div_add_mod (budget - cost) D
  have hml := Nat.mod_lt (budget - cost) hD
  obtain ⟨q, hq⟩ : ∃ x, x = (budget - cost) / D := ⟨_, rfl⟩
  obtain ⟨m, hmq⟩ : ∃ x, x = (budget - cost) % D := ⟨_, rfl⟩
  rw [← hq] at eN hdm
  rw [← hmq] at hdm hml
  have hq1 : ∀ k : Nat, (k + 1) * D = k * D + D := fun k => Nat.succ_mul k D
  rw [Nat.mul_comm D q] at hdm
  by_cases hn : ((lease - 1) * (million - ppm) * million - pause * ((million - ppm) * (million + ppm))) /
      ((million + ppm) * million) = 0
  · rw [if_pos hn]
    have hq0 : q = 0 := by rw [← eN, hn]; rfl
    subst hq0
    simp only [Bool.false_eq_true, false_iff, false_implies, and_true, not_and]
    intro _
    rw [Nat.zero_add, Nat.one_mul]
    rw [Nat.zero_mul] at hdm
    omega
  rw [if_neg hn]
  have hq0 : q ≠ 0 := by
    intro h; apply hn; apply BitVec.eq_of_toNat_eq; rw [eN, h]; rfl
  have eR : (((lease - 1) * (million - ppm) * million - pause * ((million - ppm) * (million + ppm))) /
      ((million + ppm) * million) - 1).toNat = q - 1 := by
    rw [toNat_sub_le _ _ (by rw [eN]; simp; omega), eN]; simp
  simp only [eR, true_iff, forall_const]
  have hq' : q - 1 + 1 = q := by omega
  rw [hq', hq1 q]
  have : D ≤ q * D := Nat.le_mul_of_pos_left D (by omega)
  refine ⟨⟨⟨by omega, by omega, by omega, by omega⟩, ?_⟩, by omega, by omega⟩
  rw [Nat.zero_add, Nat.one_mul]
  omega

/-! ### The heartbeat rule -/

/-- Spec section 4: `(max(heartbeat, rpc) + rpc) / (1 - ρ) < hold`, for whole
milliseconds: `(max(heartbeat, rpc) + rpc) / (1 - ρ) ≤ hold - 1`, multiplied
out by `(1 - ρ) 10^6`. -/
def HeartbeatOk (heartbeat rpc ppm hold : Nat) : Prop :=
  (max heartbeat rpc + rpc) * 1000000 + (1000000 - ppm) ≤ hold * (1000000 - ppm)

theorem heartbeatFits_spec (heartbeat rpc ppm hold : w64) :
    heartbeatFits heartbeat rpc ppm hold = true ↔
      ppm.toNat < 1000000 ∧ heartbeat.toNat ≤ 3600000 ∧ rpc.toNat ≤ 3600000 ∧
        hold.toNat ≤ 3600000 ∧ HeartbeatOk heartbeat.toNat rpc.toNat ppm.toNat hold.toNat := by
  unfold heartbeatFits HeartbeatOk
  have hm := toNat_million
  have hmax : (maxLeaseMs).toNat = 3600000 := by simp [maxLeaseMs]
  by_cases hg : uint.Z million ≤ uint.Z ppm ∨ uint.Z maxLeaseMs < uint.Z heartbeat ∨
      uint.Z maxLeaseMs < uint.Z rpc ∨ uint.Z maxLeaseMs < uint.Z hold
  · rw [if_pos hg]
    simp only [uint.Z, hm, hmax, Int.ofNat_le, Int.ofNat_lt] at hg
    simp only [Bool.false_eq_true, false_iff, not_and]
    omega
  rw [if_neg hg]
  simp only [uint.Z, hm, hmax, not_or, Int.ofNat_lt, Int.ofNat_le] at hg
  obtain ⟨hp, hh, hr, hho⟩ := hg
  have eSp : (if uint.Z heartbeat < uint.Z rpc then rpc else heartbeat).toNat =
      max heartbeat.toNat rpc.toNat := by
    by_cases h : uint.Z heartbeat < uint.Z rpc
    · rw [if_pos h]; simp only [uint.Z, Int.ofNat_lt] at h; omega
    · rw [if_neg h]; simp only [uint.Z, Int.ofNat_lt] at h; omega
  generalize hs : (if uint.Z heartbeat < uint.Z rpc then rpc else heartbeat) = sp at eSp ⊢
  have eT : (sp + rpc).toNat = max heartbeat.toNat rpc.toNat + rpc.toNat :=
    by rw [toNat_add_lt _ _ (by omega), eSp]
  have eTM : ((sp + rpc) * million).toNat = (max heartbeat.toNat rpc.toNat + rpc.toNat) * 1000000 := by
    rw [toNat_mul_lt _ _ (by rw [eT, hm]; omega), eT, hm]
  have eB : (million - ppm).toNat = 1000000 - ppm.toNat := toNat_sub_le _ _ (by omega)
  have eNum : ((sp + rpc) * million + (million - ppm) - 1).toNat =
      (max heartbeat.toNat rpc.toNat + rpc.toNat) * 1000000 + (1000000 - ppm.toNat) - 1 := by
    rw [toNat_sub_le _ _ (by rw [toNat_add_lt _ _ (by rw [eTM, eB]; omega), eTM, eB]; simp; omega),
      toNat_add_lt _ _ (by rw [eTM, eB]; omega), eTM, eB]
    simp
  simp only [decide_eq_true_eq, uint.Z, Int.ofNat_lt, BitVec.toNat_udiv, eNum, eB]
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  constructor
  · intro h; exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  · intro ⟨_, _, _, _, h⟩; omega

/-! ### The store's condition -/

theorem conditionHolds_spec (hasExpect : Bool) (expect : w64) (present : Bool)
    (current : cirello_io.dynamolock.v5.internal.core.Record) :
    conditionHolds hasExpect expect present current = true ↔
      (hasExpect = false ∧ present = false) ∨
        (hasExpect = true ∧ present = true ∧ current.Version' = expect) := by
  unfold conditionHolds
  cases hasExpect <;> cases present <;> simp

/-! ### The driver's decode check -/

/-- `recordValid` (`core.RecordValid`, run by `decode` on every item) gives the
facts the refinement's `RecR` needs of a record the core receives: a present
version is at least 1, and fence is between 1 and version. -/
theorem recordValid_spec (r : cirello_io.dynamolock.v5.internal.core.Record) :
    recordValid r = true ↔
      (1 ≤ r.Owner'.toNat ∧ 1 ≤ r.Fence'.toNat ∧ 1 ≤ r.Version'.toNat ∧
        r.Fence'.toNat ≤ r.Version'.toNat ∧ r.Owner'.toNat ≤ 2 ^ 63 - 1 ∧
        r.Fence'.toNat ≤ 2 ^ 63 - 1 ∧ r.Version'.toNat ≤ 2 ^ 63 - 1 ∧ r.Writer'.toNat ≤ 2 ^ 63 - 1) := by
  have c : BitVec.toNat (9223372036854775807 : w64) = 9223372036854775807 := by decide
  simp only [recordValid, maxWordV, uint.Z, c, Bool.and_eq_true, decide_eq_true_eq, Int.ofNat_le]
  omega

end DynamoLock.M
end Perennial
