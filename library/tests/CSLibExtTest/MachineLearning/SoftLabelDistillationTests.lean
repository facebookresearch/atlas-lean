/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.SoftLabelDistillation
import MathlibExt.Analysis.SpecialFunctions.LogSumExp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tests for soft-label empirical risks

* A single input and 2 labels with true law $(9/10, 1/10)$, the log-loss of the predictor
  $(4/5, 1/5)$ and the teacher $(17/20, 3/20)$: $V_{\mathrm{hard}} = (9/100)(\log 4)^2$,
  $V_t = 0$ and $b = (1/20)\log 4$, so the soft risk has the smaller mean squared error exactly
  when $N < 36$.
* With the true law as teacher in the same example, the variances of both empirical risks
  differ by $(9/100)(\log 4)^2/N$, and the summed variances of the gradients in the logits by
  $(9/50)/N$.
* For softmax predictions, the coordinates of the gradient in the logits are the derivative of
  the log-loss.

Every hypothesis of the theorems is proved for these examples.
-/

namespace CSLibExtTest.MachineLearning.SoftLabelDistillation

open Real Finset Cslib.MachineLearning.SoftLabelDistillation
open MathlibExt.Probability.FiniteProbability

-- The law of the single input.
private noncomputable def μ₀ : Unit → ℝ := fun _ => 1

-- The true conditional law of the labels.
private noncomputable def p₀ : Unit → Fin 2 → ℝ := fun _ => ![9 / 10, 1 / 10]

-- The teacher.
private noncomputable def t₀ : Unit → Fin 2 → ℝ := fun _ => ![17 / 20, 3 / 20]

-- The log-loss of the predictor `(4/5, 1/5)`.
private noncomputable def f₀ : Unit → Fin 2 → ℝ := fun _ => ![-log (4 / 5), -log (1 / 5)]

private theorem hμ₀ : ∑ x, μ₀ x = 1 := by simp [μ₀]

private theorem hp₀ : ∀ x, ∑ y, p₀ x y = 1 := fun _ => by
  simp [p₀, Fin.sum_univ_two]; norm_num

private theorem hp0₀ : ∀ x y, 0 ≤ p₀ x y := by
  intro x y; fin_cases y <;> norm_num [p₀]

private theorem log_four_pos : 0 < log 4 := log_pos (by norm_num)

private theorem f₀_zero : f₀ () 0 = log 5 - log 4 := by
  rw [show f₀ () 0 = -log (4 / 5) from rfl, log_div (by norm_num) (by norm_num)]; ring

private theorem f₀_one : f₀ () 1 = log 5 := by
  rw [show f₀ () 1 = -log (1 / 5) from rfl, one_div, log_inv, neg_neg]

-- The variance of the loss under the law of a pair.
private theorem v_hard : variance (jointLaw μ₀ p₀) (fun z => f₀ z.1 z.2) = 9 / 100 * log 4 ^ 2 := by
  simp only [variance, expectation, jointLaw, Fintype.sum_prod_type, Fintype.univ_unit,
    Finset.sum_singleton, Fin.sum_univ_two, μ₀, p₀, Matrix.cons_val_zero, Matrix.cons_val_one,
    f₀_zero, f₀_one]
  ring

-- The bias of the teacher.
private theorem bias : ∑ x, μ₀ x * ∑ y, (t₀ x y - p₀ x y) * f₀ x y = 1 / 20 * log 4 := by
  simp only [Fintype.univ_unit, Finset.sum_singleton, Fin.sum_univ_two, μ₀, t₀, p₀,
    Matrix.cons_val_zero, Matrix.cons_val_one, f₀_zero, f₀_one]
  ring

-- The variance over the single input is `0`.
private theorem v_t : variance μ₀ (fun x => ∑ y, t₀ x y * f₀ x y) = 0 := by
  simp [variance, expectation, μ₀]

-- The soft risk has the smaller mean squared error exactly when `N < 36`.
example {N : ℕ} (hN : 0 < N) :
    expectation (fun ω : Fin N → Unit × Fin 2 => ∏ k, jointLaw μ₀ p₀ (ω k))
          (fun ω => (softRisk t₀ f₀ ω - ∑ x, μ₀ x * ∑ y, p₀ x y * f₀ x y) ^ 2) <
        expectation (fun ω : Fin N → Unit × Fin 2 => ∏ k, jointLaw μ₀ p₀ (ω k))
          (fun ω => (hardRisk f₀ ω - ∑ x, μ₀ x * ∑ y, p₀ x y * f₀ x y) ^ 2) ↔
      N < 36 := by
  have hb : ∑ x, μ₀ x * ∑ y, (t₀ x y - p₀ x y) * f₀ x y ≠ 0 := by
    rw [bias]; have := log_four_pos; positivity
  rw [(imperfect_teacher hμ₀ hp₀ t₀ f₀ hN hb).1, v_hard, v_t, bias]
  have h4 := log_four_pos
  rw [show (9 / 100 * log 4 ^ 2 - 0) / (1 / 20 * log 4) ^ 2 = (36 : ℝ) by field_simp; ring]
  exact_mod_cast Iff.rfl

-- With the true law as teacher, the variance gap of the empirical risks.
example {N : ℕ} (hN : 0 < N) :
    variance (fun ω : Fin N → Unit × Fin 2 => ∏ k, jointLaw μ₀ p₀ (ω k)) (hardRisk f₀) -
        variance (fun ω : Fin N → Unit × Fin 2 => ∏ k, jointLaw μ₀ p₀ (ω k)) (softRisk p₀ f₀) =
      9 / 100 * log 4 ^ 2 / N := by
  rw [(true_teacher (μ := μ₀) (p := p₀) (fun _ => by simp [μ₀]) hμ₀
    hp0₀ hp₀ f₀ hN).2.1]
  congr 1
  simp only [expectation, variance, Fintype.univ_unit, Finset.sum_singleton, Fin.sum_univ_two, μ₀,
    p₀, Matrix.cons_val_zero, Matrix.cons_val_one, f₀_zero, f₀_one]
  ring

-- With the true law as teacher, the summed variance gap of the gradients in the logits.
example (q : Unit → Fin 2 → ℝ) {N : ℕ} (hN : 0 < N) :
    ∑ x₀, ∑ l, (variance (fun ω : Fin N → Unit × Fin 2 => ∏ k, jointLaw μ₀ p₀ (ω k))
          (hardRisk (logitGradient q x₀ l)) -
        variance (fun ω : Fin N → Unit × Fin 2 => ∏ k, jointLaw μ₀ p₀ (ω k))
          (softRisk p₀ (logitGradient q x₀ l))) = 9 / 50 / N := by
  rw [(soft_gradient (μ := μ₀) (p := p₀) (fun _ => by simp [μ₀]) hμ₀
    hp0₀ hp₀ q hN).2]
  congr 1
  simp [expectation, μ₀, p₀, Fin.sum_univ_two]
  norm_num

-- For softmax predictions, the coordinates of the gradient in the logits are the derivative of
-- the log-loss.
example (z : Fin 2 → ℝ) (y : Fin 2) :
    HasFDerivAt (fun w => -log (softmax w y))
      (dotL fun l => logitGradient (fun _ : Unit => softmax z) () l () y) z := by
  have h := (hasFDerivAt_logSumExp z).sub (hasFDerivAt_apply y z)
  have hf : (fun w : Fin 2 → ℝ => -log (softmax w y)) = fun w => logSumExp w - w y := by
    funext w; rw [log_softmax]; ring
  rw [hf]
  convert h using 1
  ext v
  simp [dotL_apply, logitGradient, dotProduct, Fin.sum_univ_two, mul_sub]

end CSLibExtTest.MachineLearning.SoftLabelDistillation
