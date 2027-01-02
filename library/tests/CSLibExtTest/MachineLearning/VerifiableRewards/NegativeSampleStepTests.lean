/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.VerifiableRewards.NegativeSampleStep
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-!
# Tests for one step against a wrong answer

* For the probabilities $1/10$, $17/20$ and $1/20$ and $\eta = 1$, one step against the first
  answer lowers the third from $1/20$ to less than $3/100$.
* For the same probabilities and step, the second answer rises above $9/10$.

The examples have no hypothesis.
-/

namespace CSLibExtTest.MachineLearning.VerifiableRewards.NegativeSampleStep

open Real Finset Cslib.MachineLearning.VerifiableRewards.NegativeSampleStep

-- the logits of the probabilities `1/10`, `17/20` and `1/20`
private noncomputable def θ : Fin 3 → ℝ := ![log (1 / 10), log (17 / 20), log (1 / 20)]

-- the softmax policy of these logits
private theorem softmax_θ : softmax θ = ![1 / 10, 17 / 20, 1 / 20] := by
  have hexp : ∀ i, exp (θ i) = (![1 / 10, 17 / 20, 1 / 20] : Fin 3 → ℝ) i := by
    intro i
    fin_cases i
    · exact exp_log (by norm_num)
    · exact exp_log (by norm_num)
    · exact exp_log (by norm_num)
  funext i
  rw [softmax, hexp, Finset.sum_congr rfl fun j _ => hexp j, Fin.sum_univ_three]
  norm_num

-- the probabilities after the step, with `exp (1/20)` as a common factor
private theorem step_eq (i : Fin 3) :
    softmax (negStep 1 θ 0) i =
      (![10⁻¹ * exp (-(19 / 20)), 17 / 20 * exp (4 / 5), 20⁻¹] : Fin 3 → ℝ) i * exp 20⁻¹ /
        ((10⁻¹ * exp (-(19 / 20)) + 17 / 20 * exp (4 / 5) + 20⁻¹) * exp 20⁻¹) := by
  have e1 : exp (10⁻¹ - 1) = exp (-(19 / 20)) * exp 20⁻¹ := by rw [← exp_add]; norm_num
  have e2 : exp (17 / 20) = exp (4 / 5) * exp 20⁻¹ := by rw [← exp_add]; norm_num
  have h := softmax_negStep 1 θ 0 i
  rw [softmax_θ] at h
  rw [h]
  fin_cases i <;> simp [Fin.sum_univ_three, e1, e2] <;> ring

-- `exp (4/5) ≥ 53/25` and `exp (-(19/20)) ≤ 1`
private theorem exp_bounds : (53 / 25 : ℝ) ≤ exp (4 / 5) ∧ exp (-(19 / 20)) ≤ 1 := by
  refine ⟨le_trans (by norm_num) (quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5)), ?_⟩
  rw [exp_le_one_iff]; norm_num

/-- For the probabilities $1/10$, $17/20$ and $1/20$ and $\eta = 1$, one step against the first
answer lowers the third from $1/20$ to less than $3/100$. -/
example : softmax θ 2 = 1 / 20 ∧ softmax (negStep 1 θ 0) 2 < 3 / 100 := by
  refine ⟨by rw [softmax_θ]; rfl, ?_⟩
  obtain ⟨h1, -⟩ := exp_bounds
  have h0 := exp_pos (-(19 / 20) : ℝ)
  have hE := exp_pos (4 / 5 : ℝ)
  have ha := exp_pos (20⁻¹ : ℝ)
  rw [step_eq, mul_div_mul_right _ _ ha.ne', div_lt_iff₀ (by positivity)]
  simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  nlinarith

/-- For the same probabilities and step, the second answer rises above $9/10$. -/
example : softmax θ 1 = 17 / 20 ∧ 9 / 10 < softmax (negStep 1 θ 0) 1 := by
  refine ⟨by rw [softmax_θ]; rfl, ?_⟩
  obtain ⟨h1, h2⟩ := exp_bounds
  have h0 := exp_pos (-(19 / 20) : ℝ)
  have ha := exp_pos (20⁻¹ : ℝ)
  rw [step_eq, mul_div_mul_right _ _ ha.ne', lt_div_iff₀ (by positivity)]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  nlinarith

end CSLibExtTest.MachineLearning.VerifiableRewards.NegativeSampleStep
