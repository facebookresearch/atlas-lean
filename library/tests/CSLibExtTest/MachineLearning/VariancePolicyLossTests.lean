/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.VariancePolicyLoss

/-!
# Tests for the variance loss

One prompt, two responses, the uniform reference policy, `β = 1` and the reward `(0, log 3)`, so
that the tilted policy is `(1/4, 3/4)`.

* The loss vanishes at `(1/4, 3/4)` under the uniform sampling policy and under the sampling
  policy `(1/3, 2/3)`.
* The loss is positive at the uniform policy, under the uniform sampling policy.
* For the softmax family `θ ↦ (1/(1 + e^θ), e^θ/(1 + e^θ))` and every `θ₀`, the loss with the
  sampling policy frozen at `π_{θ₀}` has `-1` times the derivative of the objective.
-/

namespace CSLibExtTest.MachineLearning.VariancePolicyLoss

open Cslib.MachineLearning.VariancePolicyLoss Cslib.MachineLearning.KLRegularizedReward

/-- The distribution `(a, 1 - a)` on two responses, for `0 ≤ a ≤ 1`. -/
noncomputable def pmf2 (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) : PMF (Fin 2) :=
  PMF.ofFintype (fun y => ENNReal.ofReal (![a, 1 - a] y)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => by fin_cases y <;> simp [h0, h1]]
    simp [Fin.sum_univ_two])

theorem pmf2_toReal (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) (y : Fin 2) :
    (pmf2 a h0 h1 y).toReal = ![a, 1 - a] y := by
  rw [pmf2, PMF.ofFintype_apply, ENNReal.toReal_ofReal]
  fin_cases y <;> simp [h0, h1]

theorem pmf2_pos {a : ℝ} (h0 : 0 < a) (h1 : a < 1) (y : Fin 2) :
    0 < pmf2 a h0.le h1.le y := by
  rw [pmf2, PMF.ofFintype_apply, ENNReal.ofReal_pos]
  fin_cases y <;> simp [h0, h1]

/-- The uniform reference policy. -/
noncomputable def ref : Unit → PMF (Fin 2) := fun _ => pmf2 (1 / 2) (by norm_num) (by norm_num)

/-- The reward `(0, log 3)`. -/
noncomputable def reward : Unit × Fin 2 → ℝ := fun p => ![0, Real.log 3] p.2

theorem ref_pos (x : Unit) (y : Fin 2) : 0 < ref x y := pmf2_pos (by norm_num) (by norm_num) y

/-- The tilted policy `(1/4, 3/4)`. -/
noncomputable def tilted : Unit → PMF (Fin 2) := fun _ => pmf2 (1 / 4) (by norm_num) (by norm_num)

theorem tilted_eq : tilted () = optimalPolicy reward ref 1 () := by
  have hZ : partitionFunction reward ref 1 () = 2 := by
    simp [partitionFunction, ref, reward, pmf2_toReal, Fin.sum_univ_two,
      Real.exp_log (by norm_num : (0 : ℝ) < 3)]
    norm_num
  refine PMF.ext fun y => (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _)
    (PMF.apply_ne_top _ _)).1 ?_
  rw [optimalPolicy_toReal, hZ]
  fin_cases y <;> simp [tilted, ref, reward, pmf2_toReal, Real.exp_log] <;> norm_num

example : varianceLoss (fun _ => 1) reward ref 1 ref tilted = 0 := by
  have S := varianceLoss_spec (E := ℝ) (fun _ : Unit => (1 : ℝ)) reward ref_pos 1
  exact (S.1 one_ne_zero (fun _ => zero_le_one) ref tilted ref_pos
    (fun _ y => pmf2_pos (by norm_num) (by norm_num) y)).2 fun x _ => tilted_eq

example : varianceLoss (fun _ => 1) reward ref 1
    (fun _ => pmf2 (1 / 3) (by norm_num) (by norm_num)) tilted = 0 := by
  have S := varianceLoss_spec (E := ℝ) (fun _ : Unit => (1 : ℝ)) reward ref_pos 1
  exact (S.1 one_ne_zero (fun _ => zero_le_one) _ tilted
    (fun _ y => pmf2_pos (by norm_num) (by norm_num) y)
    (fun _ y => pmf2_pos (by norm_num) (by norm_num) y)).2 fun x _ => tilted_eq

example : 0 < varianceLoss (fun _ => 1) reward ref 1 ref ref := by
  have S := varianceLoss_spec (E := ℝ) (fun _ : Unit => (1 : ℝ)) reward ref_pos 1
  refine lt_of_le_of_ne ?_ fun h => ?_
  · unfold varianceLoss
    positivity
  · have := congrArg (fun p : PMF (Fin 2) => (p 0).toReal)
      ((S.1 one_ne_zero (fun _ => zero_le_one) ref ref ref_pos ref_pos).1 h.symm () one_pos)
    rw [← tilted_eq] at this
    simp [ref, tilted, pmf2_toReal] at this

theorem softmax_bounds (θ : ℝ) : 0 < 1 / (1 + Real.exp θ) ∧ 1 / (1 + Real.exp θ) < 1 := by
  have he := Real.exp_pos θ
  exact ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩

/-- The softmax family `θ ↦ (1/(1 + e^θ), e^θ/(1 + e^θ))`, for one prompt. -/
noncomputable def softmax (θ : ℝ) : Unit → PMF (Fin 2) :=
  fun _ => pmf2 (1 / (1 + Real.exp θ)) (softmax_bounds θ).1.le (softmax_bounds θ).2.le

theorem softmax_differentiableAt (θ₀ : ℝ) (x : Unit) (y : Fin 2) :
    DifferentiableAt ℝ (fun θ => (softmax θ x y).toReal) θ₀ := by
  have h0 : DifferentiableAt ℝ (fun θ => 1 / (1 + Real.exp θ)) θ₀ :=
    (differentiableAt_const 1).div ((differentiableAt_const 1).add Real.differentiableAt_exp)
      (by positivity)
  simp only [softmax, pmf2_toReal]
  fin_cases y
  · exact h0
  · exact (differentiableAt_const 1).sub h0

example (θ₀ : ℝ) : ∃ D : ℝ →L[ℝ] ℝ,
    HasFDerivAt (fun θ => ∑ x, 1 * ∑ y, (softmax θ x y).toReal *
      regularizedReward reward ref 1 (softmax θ) x y) D θ₀ ∧
    HasFDerivAt (fun θ => varianceLoss (fun _ => 1) reward ref 1 (softmax θ₀) (softmax θ))
      ((-1 : ℝ) • D) θ₀ :=
  (varianceLoss_spec (E := ℝ) (fun _ : Unit => (1 : ℝ)) reward ref_pos 1).2 softmax θ₀
    (softmax_differentiableAt θ₀)
    (fun _ y => pmf2_pos (softmax_bounds θ₀).1 (softmax_bounds θ₀).2 y) |>.2

end CSLibExtTest.MachineLearning.VariancePolicyLoss
