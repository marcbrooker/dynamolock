/-
The timing argument behind P1 (spec 3.2), over real time and drifting clocks.

`holdWindow_spec` (Props.lean) shows the hold window `H` the Go code computes
satisfies `HoldOk`, the integer form of `(H + 1)/(1 - ρ) + δ ≤ (L - 1)/(1 + ρ)`.
This file shows why that inequality is enough. It ports lease-client's
`LockCore/Clocks.lean` (`holdSafe_real`, `holder_acts_before_takeover`,
the one-millisecond counterexample), which uses Mathlib's reals. This project
has no Mathlib, so real time is an integer count of ticks of `1/S` ms, for an
arbitrary resolution `S ≥ 1` (a theorem for every `S`), and ρ = ppm / 10^6 is
kept as the integer `ppm`. A clock is any function from real time to local
time, both in ticks, whose rate stays within `[1 - ρ, 1 + ρ]` (assumption A1):
`(10^6 - ppm) (t₂ - t₁) ≤ 10^6 (c t₂ - c t₁) ≤ (10^6 + ppm) (t₂ - t₁)`. The core
sees a clock only as whole milliseconds, `c t / S` (floor, since `S > 0`).

The two theorems at the end are about the fork's own `isValid` and `mayWrite`
(Model.lean), with the hold window of `holdWindow`: a holder whose `isValid`
allowed an action that takes effect at most `δ` after the check acts before
any waiter whose `mayWrite` lets it take over.

Not covered: that the Veil model's single discrete clock, with
`holdMax = H` and `waitMin = L`, describes every such real-time run. This
file proves the inequality that argument rests on, not the abstraction.
-/
module

public import DynamoLock.Proof.Props

@[expose] public section

noncomputable section

set_option linter.deprecated false

namespace Perennial
namespace DynamoLock.M

variable [GooseExts]

local notation "Cfg" => cirello_io.dynamolock.v5.internal.core.Config
local notation "Obs" => cirello_io.dynamolock.v5.internal.core.Observation
local notation "St" => cirello_io.dynamolock.v5.internal.core.State

namespace Clocks

/-- A local clock `c` (real ticks to local ticks) whose rate stays within
`[1 - ρ, 1 + ρ]` of real time, `ρ = ppm / 10^6` (assumption A1). -/
def RateBounded (ppm : Nat) (c : Int → Int) : Prop :=
  ∀ t₁ t₂, t₁ ≤ t₂ →
    ((1000000 : Int) - ppm) * (t₂ - t₁) ≤ 1000000 * (c t₂ - c t₁) ∧
    1000000 * (c t₂ - c t₁) ≤ ((1000000 : Int) + ppm) * (t₂ - t₁)

/-- `HoldOk` implies `ppm < 10^6` and `1 ≤ L`, so its natural-number
subtractions do not truncate. -/
theorem holdOk_ranges {H L P ppm : Nat} (hs : HoldOk H L P ppm) : ppm < 1000000 ∧ 1 ≤ L := by
  unfold HoldOk at hs
  have hp : 0 < (H + 1) * (1000000 + ppm) * 1000000 :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  constructor
  · refine Classical.byContradiction fun h => ?_
    have : 1000000 - ppm = 0 := by omega
    rw [this] at hs
    simp only [Nat.zero_mul, Nat.mul_zero, Nat.add_zero] at hs
    omega
  · refine Classical.byContradiction fun h => ?_
    have : L - 1 = 0 := by omega
    rw [this] at hs
    simp only [Nat.zero_mul, Nat.mul_zero, Nat.add_zero] at hs
    omega

/-- `HoldOk` over the integers, without truncating subtraction. -/
theorem holdOk_int {H L P ppm : Nat} (hs : HoldOk H L P ppm) :
    ppm < 1000000 ∧ 1 ≤ L ∧
      ((H : Int) + 1) * (1000000 + ppm) * 1000000 +
          P * ((1000000 - ppm) * (1000000 + ppm)) ≤
        ((L : Int) - 1) * (1000000 - ppm) * 1000000 := by
  obtain ⟨hr, hL⟩ := holdOk_ranges hs
  refine ⟨hr, hL, ?_⟩
  unfold HoldOk at hs
  have hs' : (((H + 1) * (1000000 + ppm) * 1000000 +
      P * ((1000000 - ppm) * (1000000 + ppm)) : Nat) : Int) ≤
      (((L - 1) * (1000000 - ppm) * 1000000 : Nat) : Int) := Int.ofNat_le.mpr hs
  have e1 : (((1000000 - ppm : Nat)) : Int) = 1000000 - ppm := by omega
  have e2 : (((L - 1 : Nat)) : Int) = (L : Int) - 1 := by omega
  simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one, e1, e2] at hs'
  exact hs'

/-- Floor division by `S > 0`: `S * (x / S) ≤ x < S * (x / S + 1)`. -/
theorem floor_bounds (x S : Int) (hS : 0 < S) : S * (x / S) ≤ x ∧ x < S * (x / S + 1) := by
  have h1 := Int.mul_ediv_add_emod x S
  have h2 := Int.emod_nonneg x (Int.ne_of_gt hS)
  have h3 := Int.emod_lt_of_pos x hS
  rw [Int.mul_add, Int.mul_one]
  constructor <;> omega

/-- **A holder's action takes effect before a waiter takes over** (P1's
timing argument, spec 3.2), over integer ticks of `1/S` ms and `HoldOk`.

The holder sent the write that started its lease at real time `rs`; its
lease start is its clock's whole-millisecond reading then. At real time `t`
its reading is at most `H` whole milliseconds later, and the action it
checks takes effect at `e ≤ t + δ`, `δ ≤ P` ms. A waiter started its timer
for that write's version at `r₀ ≥ rs` and takes over at `t'`, once its own
reading is `L` whole milliseconds past its reading at `r₀`. If `H` satisfies
`HoldOk H L P ppm` and both clocks are within `ppm`, then `e < t'`. -/
theorem holder_acts_before_takeover {L P ppm H : Nat} (hs : HoldOk H L P ppm)
    {S : Int} (hS : 0 < S) {h w : Int → Int}
    (hh : RateBounded ppm h) (hw : RateBounded ppm w)
    {rs t e δ r₀ t' : Int}
    (hvalid : h t / S - h rs / S ≤ (H : Int))
    (he : e ≤ t + δ) (hδ : δ ≤ (P : Int) * S)
    (hr₀ : rs ≤ r₀)
    (htake : (L : Int) ≤ w t' / S - w r₀ / S) :
    e < t' := by
  obtain ⟨hr, hL, hineq⟩ := holdOk_int hs
  have hr' : (ppm : Int) < 1000000 := by omega
  have hL' : (1 : Int) ≤ L := by omega
  have hppm0 : (0 : Int) ≤ ppm := Int.natCast_nonneg _
  have ha : 0 < (1000000 : Int) - ppm := by omega
  have hb : 0 < (1000000 : Int) + ppm := by omega
  -- The holder: less than H + 1 local milliseconds since the send.
  have hloc : h t - h rs < ((H : Int) + 1) * S := by
    have a1 := (floor_bounds (h t) S hS).2
    have a2 := (floor_bounds (h rs) S hS).1
    have : S * (h t / S) - S * (h rs / S) ≤ S * (H : Int) := by
      rw [← Int.mul_sub]; exact Int.mul_le_mul_of_nonneg_left hvalid (Int.le_of_lt hS)
    rw [Int.add_mul, Int.one_mul]
    rw [Int.mul_add, Int.mul_one] at a1
    rw [Int.mul_comm (H : Int) S]
    omega
  have hx : ((1000000 : Int) - ppm) * (t - rs) < 1000000 * (((H : Int) + 1) * S) := by
    rcases Int.le_total rs t with hle | hlt
    · exact Int.lt_of_le_of_lt (hh rs t hle).1 (Int.mul_lt_mul_of_pos_left hloc (by omega))
    · have : ((1000000 : Int) - ppm) * (t - rs) ≤ 0 :=
        Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt ha) (by omega)
      have : 0 < 1000000 * (((H : Int) + 1) * S) :=
        Int.mul_pos (by omega) (Int.mul_pos (by omega) hS)
      omega
  -- The waiter: more than L - 1 local milliseconds since it started timing.
  have hwloc : ((L : Int) - 1) * S < w t' - w r₀ := by
    have a1 := (floor_bounds (w t') S hS).1
    have a2 := (floor_bounds (w r₀) S hS).2
    have : S * (L : Int) ≤ S * (w t' / S) - S * (w r₀ / S) := by
      rw [← Int.mul_sub]; exact Int.mul_le_mul_of_nonneg_left htake (Int.le_of_lt hS)
    rw [Int.mul_add, Int.mul_one] at a2
    rw [Int.sub_mul, Int.one_mul, Int.mul_comm (L : Int) S]
    omega
  have hord : r₀ ≤ t' := by
    refine Classical.byContradiction fun hge => ?_
    have hlt : t' < r₀ := Int.lt_of_not_ge hge
    have h1 := (hw t' r₀ (Int.le_of_lt hlt)).1
    have h2 : 0 < ((1000000 : Int) - ppm) * (r₀ - t') := Int.mul_pos ha (by omega)
    have h3 : 0 ≤ (L : Int) - 1 := by omega
    have h4 : 0 ≤ ((L : Int) - 1) * S := Int.mul_nonneg h3 (Int.le_of_lt hS)
    omega
  have hy : 1000000 * (((L : Int) - 1) * S) < ((1000000 : Int) + ppm) * (t' - r₀) :=
    Int.lt_of_lt_of_le (Int.mul_lt_mul_of_pos_left hwloc (by omega)) ((hw r₀ t' hord).2)
  -- Combine, multiplying by (1 - ρ)(1 + ρ) 10^6: suppose t' ≤ e.
  refine Classical.byContradiction fun hcon => ?_
  have hle : t' ≤ t + (P : Int) * S := by omega
  have hz : t' - r₀ ≤ (t - rs) + (P : Int) * S := by omega
  -- (M - r) M (L-1) S < (M - r)(M + r)(t' - r₀) ≤ (M - r)(M + r)((t - rs) + P S)
  have c1 := Int.mul_lt_mul_of_pos_left hy ha
  have c2 := Int.mul_le_mul_of_nonneg_left hz (Int.le_of_lt (Int.mul_pos ha hb))
  have c3 := Int.mul_lt_mul_of_pos_left hx hb
  -- Expand: all remaining products are of the atoms below, linear in them.
  have e1 : ((1000000 : Int) - ppm) * (1000000 * (((L : Int) - 1) * S)) =
      (((L : Int) - 1) * (1000000 - ppm) * 1000000) * S := by grind
  have e2 : ((1000000 : Int) - ppm) * (((1000000 : Int) + ppm) * (t' - r₀)) =
      ((1000000 - ppm) * (1000000 + ppm)) * (t' - r₀) := by grind
  have e3 : ((1000000 : Int) - ppm) * ((1000000 : Int) + ppm) * ((t - rs) + (P : Int) * S) =
      ((1000000 + ppm) * (((1000000 : Int) - ppm) * (t - rs))) +
        (P * ((1000000 - ppm) * (1000000 + ppm))) * S := by grind
  have e4 : ((1000000 : Int) + ppm) * (1000000 * (((H : Int) + 1) * S)) =
      (((H : Int) + 1) * (1000000 + ppm) * 1000000) * S := by grind
  have hS1 : (((H : Int) + 1) * (1000000 + ppm) * 1000000 +
          P * ((1000000 - ppm) * (1000000 + ppm))) * S ≤
        (((L : Int) - 1) * (1000000 - ppm) * 1000000) * S :=
    Int.mul_le_mul_of_nonneg_right hineq (Int.le_of_lt hS)
  rw [Int.add_mul] at hS1
  have c3' := c3
  omega

end Clocks

/-! ### The fork's `isValid` and `mayWrite` -/

/-- A holder's check: `isValid` at local reading `now` (whole ms) means the
lease start is at most `Hold` ms before it. -/
theorem isValid_elapsed {cfg : Cfg} {s : St} {now : w64} (hv : isValid cfg s now = true) :
    uint.Z s.LeaseStart' ≤ uint.Z now ∧ uint.Z now - uint.Z s.LeaseStart' ≤ uint.Z cfg.Hold' := by
  unfold isValid at hv
  split at hv
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨h1, h2⟩ := hv
    refine ⟨h1, ?_⟩
    have : uint.Z (now - s.LeaseStart') = uint.Z now - uint.Z s.LeaseStart' := by
      simp only [uint.Z] at *
      rw [BitVec.toNat_sub]
      omega
    omega
  · simp at hv

/-- A waiter's takeover test: `mayWrite` on an observation that is not a
release means the observation's local time is at least `Lease` ms back. -/
theorem mayWrite_elapsed {cfg : Cfg} {obs : Obs} {now : w64}
    (hrel : obs.Released' = false) (hm : mayWrite cfg obs now = true) :
    uint.Z obs.At' ≤ uint.Z now ∧ uint.Z cfg.Lease' ≤ uint.Z now - uint.Z obs.At' := by
  unfold mayWrite at hm
  rw [hrel] at hm
  simp only [Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hm
  obtain ⟨h1, h2⟩ := hm
  refine ⟨h1, ?_⟩
  have : uint.Z (now - obs.At') = uint.Z now - uint.Z obs.At' := by
    simp only [uint.Z] at *
    rw [BitVec.toNat_sub]
    omega
  omega

/-- **P1's timing argument for the fork's own code.** `cfg.Hold` is the hold
window `holdWindow` returns for `cfg.Lease`, a pause bound `P` ms and `ppm`
(so `HoldOk`, by `holdWindow_spec`, and `Proof/Core.lean` ties `holdWindow` to
the Go `HoldWindow`). A holder's `isValid` at its reading `hnow`, with lease
start `s.LeaseStart` read at the send `rs`, allows an action that takes
effect at `e ≤ t + δ`, `δ ≤ P` ms. A waiter whose observation `obs` (not a
release) was first read at `r₀ ≥ rs`, and whose `mayWrite` is true at its
reading `wnow` at real time `t'`, takes over after that action: `e < t'`.
The readings are the clocks' whole milliseconds, `c t / S`. -/
theorem model_holder_acts_before_takeover {cfg : Cfg} {P ppm : w64}
    (hhold : holdWindow cfg.Lease' P ppm = (cfg.Hold', true))
    {s : St} {obs : Obs} {hnow wnow : w64}
    (hv : isValid cfg s hnow = true) (hrel : obs.Released' = false)
    (hmw : mayWrite cfg obs wnow = true)
    {S : Int} (hS : 0 < S) {h w : Int → Int}
    (hh : Clocks.RateBounded ppm.toNat h) (hw : Clocks.RateBounded ppm.toNat w)
    {rs t e δ r₀ t' : Int}
    (hls : uint.Z s.LeaseStart' = h rs / S) (hnh : uint.Z hnow = h t / S)
    (hat : uint.Z obs.At' = w r₀ / S) (hnw : uint.Z wnow = w t' / S)
    (he : e ≤ t + δ) (hδ : δ ≤ (P.toNat : Int) * S) (hr₀ : rs ≤ r₀) :
    e < t' := by
  have hok := ((holdWindow_spec cfg.Lease' P ppm).2 (by rw [hhold])).1
  rw [hhold] at hok
  dsimp only at hok
  obtain ⟨v1, v2⟩ := isValid_elapsed hv
  obtain ⟨m1, m2⟩ := mayWrite_elapsed hrel hmw
  simp only [uint.Z] at hls hnh hat hnw v1 v2 m1 m2
  exact Clocks.holder_acts_before_takeover hok hS hh hw (by omega) he hδ hr₀ (by omega)

/-- The millisecond rounding matters: with `L = 10`, no pause and exact clock
rates, `HoldOk` allows `H = 8` but not `H = 9`, and with `H = 9` a waiter whose
clock reads 0.999 ms ahead of the holder's takes over at real time 9.001 ms
while the holder still acts at 9.5 ms (`S = 1000` ticks per ms). -/
theorem hold_one_ms_past_fails :
    HoldOk 8 10 0 0 ∧ ¬HoldOk 9 10 0 0 ∧
    ∃ (h w : Int → Int) (rs t e δ r₀ t' : Int),
      Clocks.RateBounded 0 h ∧ Clocks.RateBounded 0 w ∧ h t / 1000 - h rs / 1000 ≤ 9 ∧
      e ≤ t + δ ∧ δ ≤ 0 * 1000 ∧ rs ≤ r₀ ∧ (10 : Int) ≤ w t' / 1000 - w r₀ / 1000 ∧ t' < e := by
  refine ⟨by unfold HoldOk; omega, by unfold HoldOk; omega, id, (· + 999), 0, 9500, 9500, 0, 0, 9001,
    ?_, ?_, by simp only [id]; omega, by omega, by omega, by omega,
    by dsimp only; omega, by omega⟩
  · intro a b _; simp only [id]; omega
  · intro a b _; dsimp only; omega

end DynamoLock.M
end Perennial
