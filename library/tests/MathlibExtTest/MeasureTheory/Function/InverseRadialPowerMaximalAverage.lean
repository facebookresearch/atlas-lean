/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Function.InverseRadialPowerMaximalAverage

namespace InverseRadialPowerMaximalAverageTest

open MeasureTheory Metric ENNReal MathlibExt.MeasureTheory

/-- In $\mathbb R^3$ with $\alpha=1$, the centered maximal function of $1/|y|$, with the value $0$
at the origin, is a finite positive constant times $1/|x|$ at every $x\ne0$. -/
example : ∃ C : ℝ≥0∞, 0 < C ∧ C < ∞ ∧ ∀ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 →
    ⨆ (r : ℝ) (_ : 0 < r), ⨍⁻ y in ball x r, ‖‖y‖ ^ (-1 : ℝ)‖ₑ =
      C * ENNReal.ofReal (‖x‖ ^ (-1 : ℝ)) := by
  obtain ⟨C, hC0, hCtop, hC⟩ :=
    exists_iSup_laverage_ball_eq_mul_rpow_neg_norm (n := 3) (by norm_num) one_pos (by norm_num)
  exact ⟨C, hC0, hCtop, hC _ fun y _ => rfl⟩

/-- The value at the origin does not matter: two functions equal to $|y|^{-\alpha}$ off the origin
have the same centered maximal function at every $x\ne0$. -/
example {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α) (hαn : α < n)
    (f g : EuclideanSpace ℝ (Fin n) → ℝ) (hf : ∀ y, y ≠ 0 → f y = ‖y‖ ^ (-α))
    (hg : ∀ y, y ≠ 0 → g y = ‖y‖ ^ (-α)) (x : EuclideanSpace ℝ (Fin n)) (hx : x ≠ 0) :
    ⨆ (r : ℝ) (_ : 0 < r), ⨍⁻ y in ball x r, ‖f y‖ₑ =
      ⨆ (r : ℝ) (_ : 0 < r), ⨍⁻ y in ball x r, ‖g y‖ₑ := by
  obtain ⟨C, -, -, hC⟩ := exists_iSup_laverage_ball_eq_mul_rpow_neg_norm hn hα hαn
  rw [hC f hf x hx, hC g hg x hx]

/-- At a unit vector the centered maximal function is the constant itself. -/
example {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α) (hαn : α < n) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C < ∞ ∧ ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 →
      ⨆ (r : ℝ) (_ : 0 < r), ⨍⁻ y in ball x r, ‖‖y‖ ^ (-α)‖ₑ = C := by
  obtain ⟨C, hC0, hCtop, hC⟩ := exists_iSup_laverage_ball_eq_mul_rpow_neg_norm hn hα hαn
  refine ⟨C, hC0, hCtop, fun x hx => ?_⟩
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  rw [hC _ (fun y _ => rfl) x hx0, hx, Real.one_rpow, ENNReal.ofReal_one, mul_one]

/-- The maximal function is homogeneous of degree $-\alpha$: doubling the point divides it by
$2^\alpha$. -/
example {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α) (hαn : α < n) (x : EuclideanSpace ℝ (Fin n))
    (hx : x ≠ 0) :
    ⨆ (r : ℝ) (_ : 0 < r), ⨍⁻ y in ball ((2 : ℝ) • x) r, ‖‖y‖ ^ (-α)‖ₑ =
      ENNReal.ofReal ((2 : ℝ) ^ (-α)) *
        ⨆ (r : ℝ) (_ : 0 < r), ⨍⁻ y in ball x r, ‖‖y‖ ^ (-α)‖ₑ := by
  obtain ⟨C, -, -, hC⟩ := exists_iSup_laverage_ball_eq_mul_rpow_neg_norm hn hα hαn
  have h2x : (2 : ℝ) • x ≠ 0 := smul_ne_zero two_ne_zero hx
  rw [hC _ (fun y _ => rfl) _ h2x, hC _ (fun y _ => rfl) x hx, norm_smul, Real.norm_two,
    Real.mul_rpow zero_le_two (norm_nonneg x), ENNReal.ofReal_mul (by positivity)]
  ring

end InverseRadialPowerMaximalAverageTest
