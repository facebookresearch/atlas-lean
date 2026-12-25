/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.KLConstrainedReward
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Tests for reward maximization under a relative-entropy budget

Two responses, `false` and `true`, with the uniform reference policy and the reward `0` and `1`.
The largest reward is `1`, `κ = log 2`, and `q_s(true) = e^s / (1 + e^s)`. The budget `1/2 < log 2`
is attained by exactly one inverse temperature, and for the budget `1 ≥ log 2` the maximum of the
expected reward is `1`.
-/

open MeasureTheory InformationTheory Real Cslib.MachineLearning.KLRegularizedReward
open scoped ENNReal

namespace CSLibExtTest.MachineLearning.KLConstrainedReward

/-- The reward `0` on `false` and `1` on `true`, at the only prompt. -/
noncomputable def rew : Unit × Bool → ℝ := fun p ↦ if p.2 then 1 else 0

/-- The uniform reference policy. -/
noncomputable def πu : Unit → PMF Bool := fun _ ↦
  PMF.ofFintype (fun _ ↦ 2⁻¹) (by rw [Fintype.sum_bool, ENNReal.inv_two_add_inv_two])

theorem πu_toReal (b : Bool) : (πu () b).toReal = 1 / 2 := by
  simp [πu]

theorem πu_ne_zero (b : Bool) : πu () b ≠ 0 := by
  simp [πu]

theorem rew_ne : ∃ y y', rew ((), y) ≠ rew ((), y') := ⟨true, false, by simp [rew]⟩

theorem rmax_eq : (Finset.univ.sup' Finset.univ_nonempty fun y ↦ rew ((), y)) = 1 := by
  refine le_antisymm (Finset.sup'_le _ _ fun y _ ↦ ?_) ?_
  · cases y <;> simp [rew]
  · exact le_trans (by simp [rew]) (Finset.le_sup' (fun y ↦ rew ((), y)) (Finset.mem_univ true))

theorem kappa_eq :
    -Real.log (∑ y ∈ Finset.univ.filter (fun y ↦ rew ((), y) =
      Finset.univ.sup' Finset.univ_nonempty fun y ↦ rew ((), y)), (πu () y).toReal) =
      Real.log 2 := by
  rw [rmax_eq]
  have h : Finset.univ.filter (fun y ↦ rew ((), y) = 1) = {true} := by
    ext y
    cases y <;> simp [rew]
  rw [h, Finset.sum_singleton, πu_toReal, one_div, Real.log_inv, neg_neg]

/-- The tilted policy puts the mass `e^s / (1 + e^s)` on the better response. -/
example (s : ℝ) : (optimalPolicy rew πu s⁻¹ () true).toReal = exp s / (1 + exp s) := by
  rw [optimalPolicy_toReal]
  simp only [partitionFunction, Fintype.sum_bool, πu_toReal, rew, ite_true, Bool.false_eq_true,
    ite_false, div_inv_eq_mul, one_mul, zero_mul, Real.exp_zero]
  field_simp
  ring

/-- The budget `1/2` is attained by exactly one inverse temperature. -/
example : ∃! s, 0 ≤ s ∧ klDiv (optimalPolicy rew πu s⁻¹ ()).toMeasure (πu ()).toMeasure =
    ENNReal.ofReal (1 / 2) :=
  (isGreatest_klBudget rew πu () πu_ne_zero rew_ne).2.1.2.2 (1 / 2) (by norm_num)
    (by rw [kappa_eq]; linarith [Real.log_two_gt_d9])

/-- No tilted policy has a divergence as large as `log 2`. -/
example (s : ℝ) (hs : 0 ≤ s) : klDiv (optimalPolicy rew πu s⁻¹ ()).toMeasure (πu ()).toMeasure <
    ENNReal.ofReal (Real.log 2) := by
  have h := (isGreatest_klBudget rew πu () πu_ne_zero rew_ne).2.1.2.1 s hs
  rwa [kappa_eq] at h

/-- With the budget `1 ≥ log 2`, the maximum of the expected reward is `1`. -/
example : IsGreatest ((fun δ : PMF Bool ↦ ∑ y, (δ y).toReal * rew ((), y)) ''
    {δ | klDiv δ.toMeasure (πu ()).toMeasure ≤ ENNReal.ofReal 1}) 1 := by
  have h := (isGreatest_klBudget rew πu () πu_ne_zero rew_ne).2.2.2 1
    (by rw [kappa_eq]; linarith [Real.log_two_lt_d9])
  rwa [rmax_eq] at h

end CSLibExtTest.MachineLearning.KLConstrainedReward
