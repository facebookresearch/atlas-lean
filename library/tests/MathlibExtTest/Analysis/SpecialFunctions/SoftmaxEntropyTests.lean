/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.SoftmaxEntropy
import Mathlib.Tactic

/-!
# Tests for the entropy of the softmax along a line of logits

* At the logits $0$ on three points, the softmax is uniform with entropy $\log 3$, and the entropy
  is stationary in every direction.
* On two points with logits $(0, \log 3)$, so $\pi = (1/4, 3/4)$: the entropy is
  $\log 4 - \tfrac34 \log 3$; raising the logit of the likelier point, $g = (0, 1)$, changes it
  at the rate $-\tfrac{3}{16} \log 3 < 0$; and the softmax mean of $(0, 1)$ has gradient
  $(-\tfrac{3}{16}, \tfrac{3}{16})$.
-/

namespace MathlibExtTest.SoftmaxEntropy

open Real Finset

/-! ### Uniform logits -/

private theorem softmax_zero3 (i : Fin 3) : softmax (0 : Fin 3 → ℝ) i = 1 / 3 := by
  simp [softmax]

example : ∑ i, negMulLog (softmax (0 : Fin 3 → ℝ) i) = log 3 := by
  simp only [softmax_zero3, Fin.sum_univ_three, negMulLog, one_div, log_inv]
  ring

-- At uniform logits, `log π` is constant, so the entropy is stationary in every direction.
example (g : Fin 3 → ℝ) :
    HasDerivAt (fun t : ℝ => ∑ i, negMulLog (softmax ((0 : Fin 3 → ℝ) + t • g) i)) 0 0 := by
  convert hasDerivAt_sum_negMulLog_softmax_line (0 : Fin 3 → ℝ) g using 1
  simp only [softmax_zero3, Fin.sum_univ_three]
  ring

/-! ### Two points with logits `(0, log 3)` -/

private noncomputable def z2 : Fin 2 → ℝ := ![0, log 3]

private theorem softmax_z2_zero : softmax z2 0 = 1 / 4 := by
  simp [softmax, z2, Fin.sum_univ_two, exp_log]
  norm_num

private theorem softmax_z2_one : softmax z2 1 = 3 / 4 := by
  simp [softmax, z2, Fin.sum_univ_two, exp_log]
  norm_num

private theorem log_three_quarters : log (3 / 4) = log 3 - log 4 :=
  log_div (by norm_num) (by norm_num)

private theorem log_quarter : log (1 / 4) = -log 4 := by
  rw [one_div, log_inv]

example : ∑ i, negMulLog (softmax z2 i) = log 4 - 3 / 4 * log 3 := by
  simp only [Fin.sum_univ_two, softmax_z2_zero, softmax_z2_one, negMulLog, log_three_quarters,
    log_quarter]
  ring

-- Raising the logit of the likelier point lowers the entropy.
example : HasDerivAt (fun t : ℝ => ∑ i, negMulLog (softmax (z2 + t • ![0, 1]) i))
    (-(3 / 16 * log 3)) 0 := by
  convert hasDerivAt_sum_negMulLog_softmax_line z2 ![0, 1] using 1
  simp only [Fin.sum_univ_two, softmax_z2_zero, softmax_z2_one, log_three_quarters, log_quarter,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

example : -(3 / 16 * log 3) < 0 := by
  have := log_pos (show (1 : ℝ) < 3 by norm_num)
  linarith

-- The gradient of the softmax mean of `(0, 1)` at `(0, log 3)`.
example : HasFDerivAt (fun w => ![(0 : ℝ), 1] ⬝ᵥ softmax w) (dotL ![-(3 / 16), 3 / 16]) z2 := by
  convert hasFDerivAt_dotProduct_softmax ![0, 1] z2 using 2
  ext i
  fin_cases i <;>
    simp [dotProduct, Fin.sum_univ_two, softmax_z2_zero, softmax_z2_one] <;> norm_num

end MathlibExtTest.SoftmaxEntropy
