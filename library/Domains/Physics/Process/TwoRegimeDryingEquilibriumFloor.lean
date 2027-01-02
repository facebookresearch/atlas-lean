/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import PhyslibExt.Engineering.Process.DryingMoistureTrajectory

import Domains.Physics.Process.TwoRegimeDrying
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.Topology.Piecewise

/-!
# Drying from an initial moisture at or above equilibrium

The trajectory starts at the specified moisture and is continuous without any ordering
assumption on the critical and equilibrium moistures.

## References

- [Tamil Nadu Agricultural University, *AENG 252: Protected Cultivation and Post Harvest
  Technology* (Lecture 05, “Drying rate periods”)][eagri252drying]
-/

open Engineering.Process.Drying Set

namespace WantedExt.Physics

-- The two closed-interval formulas agree at the switch, regardless of the equilibrium level.
private lemma switched_profile {Xeq Xc X0 c kd : ℝ} (h : Xc < X0) (hc : 0 < c) :
    let tc := (X0 - Xc) / c
    let X := moistureTrajectory Xeq Xc X0 c kd
    Continuous X ∧ (∀ t ≤ tc, X t = X0 - c * t) ∧
      (∀ t, tc ≤ t → X t = Xeq + (Xc - Xeq) * Real.exp (-kd * (t - tc))) := by
  simp only [moistureTrajectory_of_critical_lt_initial h]
  set tc := (X0 - Xc) / c
  have hjoin : X0 - c * tc = Xc := by
    rw [mul_comm c, div_mul_cancel₀ _ hc.ne', sub_sub_cancel]
  refine ⟨Continuous.piecewise ?_ (by fun_prop) (by fun_prop),
    fun _ ht ↦ piecewise_eq_of_mem _ _ _ ht, ?_⟩
  · intro t ht
    obtain rfl : t = tc := frontier_Iic_subset tc ht
    simp [hjoin]
  · intro t ht
    rcases ht.eq_or_lt with rfl | hlt
    · rw [piecewise_eq_of_mem _ _ _ self_mem_Iic]
      simp [hjoin]
    · exact piecewise_eq_of_notMem _ _ _ (not_le.mpr hlt)

/-- At fixed water activity, let equilibrium moisture `Xeq ≥ 0`, initial moisture
`X0 ≥ Xeq`, and dry-solid mass `ms`, area `A`, constant drying flux `Nc`, and falling-rate
coefficient `kd` all be positive. Write `c = A * Nc / ms` and use the existing
`moistureTrajectory`, which starts at `X0` and is continuous on its real-time extension.

If `Xeq < Xc < X0`, the positive switch time is `tc = ms * (X0 - Xc) / (A * Nc)`.
For nonnegative times through `tc`, moisture is `X0 - c * t`, with derivative `-c`
before the switch, and reaches `Xc` at `tc`. From `tc` onwards it is
`Xeq + (Xc - Xeq) * exp (-kd * (t - tc))`, with derivative `-kd * (X(t) - Xeq)`
after the switch, and stays strictly above `Xeq`. Its derivative is continuous at
`tc` if and only if `kd * (Xc - Xeq) = c`.

If `Xeq ≤ X0 ≤ Xc`, use only `Xeq + (X0 - Xeq) * exp (-kd * t)` for `t ≥ 0`;
the falling-rate law holds even at zero, the equilibrium floor is preserved, and
`X0 = Xeq` is constant. Thus `X0 = Xc` has no interior switch and requires no
matching with the unused constant-rate slope. This includes `Xeq = X0 = Xc`.
Starts below equilibrium are excluded.

Source: *AENG 252*, Lecture 05, section “Drying rate periods”, for the regimes and
critical and equilibrium moisture terminology, <http://eagri.org/eagri50/AENG252/lec14.html>.
The constant and linear falling-rate laws and their rate constants are stipulated
empirical models, not formulas derived from the lecture. -/
public theorem twoRegime_drying_equilibriumFloor {Xeq Xc X0 ms A Nc kd : ℝ}
    (_heq : 0 ≤ Xeq) (h0 : Xeq ≤ X0)
    (hms : 0 < ms) (hA : 0 < A) (hNc : 0 < Nc) (_hkd : 0 < kd) :
    let c := A * Nc / ms
    let tc := ms * (X0 - Xc) / (A * Nc)
    let X := Engineering.Process.Drying.moistureTrajectory Xeq Xc X0 c kd
    X 0 = X0 ∧ Continuous X ∧
      (Xeq < Xc → Xc < X0 →
        0 < tc ∧ X tc = Xc ∧
        (∀ t : ℝ, 0 ≤ t → t ≤ tc → X t = X0 - c * t) ∧
        (∀ t : ℝ, 0 ≤ t → t < tc → HasDerivAt X (-c) t) ∧
        (∀ t : ℝ, tc ≤ t →
          X t = Xeq + (Xc - Xeq) * Real.exp (-kd * (t - tc))) ∧
        (∀ t : ℝ, tc < t → HasDerivAt X (-kd * (X t - Xeq)) t) ∧
        (∀ t : ℝ, 0 ≤ t → Xeq < X t) ∧
        (ContinuousAt (deriv X) tc ↔ kd * (Xc - Xeq) = c)) ∧
      (X0 ≤ Xc →
        (∀ t : ℝ, 0 ≤ t → X t = Xeq + (X0 - Xeq) * Real.exp (-kd * t)) ∧
        (∀ t : ℝ, 0 ≤ t → HasDerivAt X (-kd * (X t - Xeq)) t) ∧
        (∀ t : ℝ, 0 ≤ t → Xeq ≤ X t) ∧
        (X0 = Xeq → ∀ t : ℝ, 0 ≤ t → X t = Xeq)) := by
  intro c tc X
  have htime : tc = (X0 - Xc) / c := by
    dsimp [tc, c]
    rw [div_div_eq_mul_div, mul_comm (X0 - Xc)]
  rw [htime]
  rcases lt_or_ge Xc X0 with hs | hn
  · have hc : 0 < c := div_pos (mul_pos hA hNc) hms
    obtain ⟨hcont, hleft, hright⟩ := switched_profile (Xeq := Xeq) (kd := kd) hs hc
    have ht := div_pos (sub_pos.mpr hs) hc
    refine ⟨(hleft 0 ht.le).trans (by simp), hcont, ?_, fun hn ↦ (hs.not_ge hn).elim⟩
    intro hec _
    have model := two_regime_drying_with_equilibrium_floor (kd := kd) hec h0 hms hA hNc
    obtain ⟨_, hcrit, hdL, hdR, hfloor, _, hmatch⟩ := model.2.2.2.1 hs
    exact ⟨ht, hcrit, fun t _ ↦ hleft t, fun t _ ↦ hdL t, hright, hdR, fun t _ ↦ hfloor t, hmatch⟩
  · have hX : X = _ := moistureTrajectory_of_initial_le_critical hn
    rw [hX]
    refine ⟨by simp, by fun_prop, fun _ hs ↦ (hs.not_ge hn).elim, fun _ ↦ ?_⟩
    refine ⟨fun _ _ ↦ rfl, ?_, fun t _ ↦ le_add_of_nonneg_right
      (mul_nonneg (sub_nonneg.mpr h0) (Real.exp_pos _).le), ?_⟩
    · intro t _
      have harg : HasDerivAt (fun s : ℝ ↦ -kd * s) (-kd) t := by
        simpa using (hasDerivAt_id t).const_mul (-kd)
      convert (harg.exp.const_mul (X0 - Xeq)).const_add Xeq using 1
      ring
    · intro h t _
      simp [h]

end WantedExt.Physics
