/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.KLRegularizedPolicyGradient
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Tests for the policy gradient of the KL-regularized objective

* With $\beta = 0$ the objective is the expected reward and the gradient is REINFORCE's: the
  expected reward times the score.
* The logistic family on two responses, $p_\theta(\mathrm{true}) = \sigma(\theta)$, with the uniform
  reference and the reward $1$ on true and $0$ on false: the objective has derivative
  $\sigma(\theta)(1 - \sigma(\theta))(1 - \beta\theta)$.
-/

namespace CSLibExtTest.MachineLearning.KLRegularizedPolicyGradient

open Real Finset Cslib.MachineLearning.KLRegularizedReward
open scoped Gradient

/-! ### `β = 0`: REINFORCE -/

example {Y E : Type*} [Fintype Y] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (p : E → PMF Y) (r : Unit × Y → ℝ) (πref : Unit → PMF Y)
    (href : ∀ y, πref () y ≠ 0) {θ : E} (hpos : ∀ y, 0 < p θ y)
    (hdiff : ∀ y, DifferentiableAt ℝ (fun θ' => (p θ' y).toReal) θ) :
    HasGradientAt (fun θ' => ∑ y, (p θ' y).toReal * r ((), y))
      (∑ y, ((p θ y).toReal * r ((), y)) • ∇ (fun θ' => Real.log (p θ' y).toReal) θ) θ := by
  simpa [realPromptObjective] using hasGradientAt_realPromptObjective p r πref 0 () href hpos hdiff

/-! ### The logistic family on two responses -/

private noncomputable def logistic (θ : ℝ) : PMF Bool :=
  PMF.ofFintype (fun b => ENNReal.ofReal (cond b (sigmoid θ) (1 - sigmoid θ))) (by
    rw [Fintype.sum_bool, Bool.cond_true, Bool.cond_false,
      ← ENNReal.ofReal_add (sigmoid_pos θ).le (sub_nonneg.2 (sigmoid_le_one θ)),
      add_sub_cancel, ENNReal.ofReal_one])

private noncomputable def πu : Unit → PMF Bool :=
  fun _ => PMF.ofFintype (fun _ => 2⁻¹) (by rw [Fintype.sum_bool, ENNReal.inv_two_add_inv_two])

private def r2 : Unit × Bool → ℝ := fun z => cond z.2 1 0

private theorem logistic_true (θ : ℝ) : (logistic θ true).toReal = sigmoid θ := by
  rw [logistic, PMF.ofFintype_apply, Bool.cond_true, ENNReal.toReal_ofReal (sigmoid_pos θ).le]

private theorem logistic_false (θ : ℝ) : (logistic θ false).toReal = 1 - sigmoid θ := by
  rw [logistic, PMF.ofFintype_apply, Bool.cond_false,
    ENNReal.toReal_ofReal (sub_nonneg.2 (sigmoid_le_one θ))]

private theorem πu_apply (b : Bool) : (πu () b).toReal = 1 / 2 := by
  simp [πu, PMF.ofFintype_apply]

private theorem logistic_pos (θ : ℝ) (b : Bool) : 0 < logistic θ b := by
  rw [logistic, PMF.ofFintype_apply, ENNReal.ofReal_pos]
  cases b
  · exact sub_pos.2 (sigmoid_lt_one θ)
  · exact sigmoid_pos θ

private theorem score_true (θ : ℝ) :
    ∇ (fun θ' => Real.log (logistic θ' true).toReal) θ = 1 - sigmoid θ := by
  have h : HasDerivAt (fun θ' => Real.log (logistic θ' true).toReal) (1 - sigmoid θ) θ := by
    simp only [logistic_true]
    convert (hasDerivAt_sigmoid θ).log (sigmoid_pos θ).ne' using 1
    field_simp [(sigmoid_pos θ).ne']
  exact h.hasGradientAt'.gradient

private theorem score_false (θ : ℝ) :
    ∇ (fun θ' => Real.log (logistic θ' false).toReal) θ = -sigmoid θ := by
  have h1 : (1 - sigmoid θ) ≠ 0 := (sub_pos.2 (sigmoid_lt_one θ)).ne'
  have h : HasDerivAt (fun θ' => Real.log (logistic θ' false).toReal) (-sigmoid θ) θ := by
    simp only [logistic_false]
    convert ((hasDerivAt_sigmoid θ).const_sub 1).log h1 using 1
    field_simp
  exact h.hasGradientAt'.gradient

private theorem differentiableAt_logistic (θ : ℝ) (b : Bool) :
    DifferentiableAt ℝ (fun θ' => (logistic θ' b).toReal) θ := by
  cases b
  · simp only [logistic_false]
    exact (differentiableAt_const 1).sub differentiableAt_sigmoid
  · simp only [logistic_true]
    exact differentiableAt_sigmoid

-- The log-odds of the logistic family is the parameter.
private theorem log_sub_log (θ : ℝ) : Real.log (sigmoid θ) - Real.log (1 - sigmoid θ) = θ := by
  have h : 1 - sigmoid θ = sigmoid θ * Real.exp (-θ) := by
    rw [sigmoid_mul_rexp_neg, sigmoid_neg]
  rw [h, Real.log_mul (sigmoid_pos θ).ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

-- The objective along the logistic family has derivative `σ(θ) (1 - σ(θ)) (1 - β θ)`.
example (β θ : ℝ) :
    HasDerivAt (fun θ' => realPromptObjective r2 πu β () (logistic θ'))
      (sigmoid θ * (1 - sigmoid θ) * (1 - β * θ)) θ := by
  have h := (hasGradientAt_realPromptObjective logistic r2 πu β ()
    (fun b => by simp [πu, PMF.ofFintype_apply]) (logistic_pos θ)
    (differentiableAt_logistic θ)).hasDerivAt'
  refine h.congr_deriv ?_
  have hσ := sigmoid_pos θ
  have h1 : 0 < 1 - sigmoid θ := sub_pos.2 (sigmoid_lt_one θ)
  rw [Fintype.sum_bool, score_true, score_false, logistic_true, logistic_false, πu_apply,
    πu_apply, Real.log_div hσ.ne' (by norm_num), Real.log_div h1.ne' (by norm_num)]
  simp only [r2, Bool.cond_true, Bool.cond_false, smul_eq_mul]
  linear_combination (-(sigmoid θ * (1 - sigmoid θ) * β)) * log_sub_log θ

end CSLibExtTest.MachineLearning.KLRegularizedPolicyGradient
