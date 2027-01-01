/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.Trigonometric.TwoMulCosPiDivSeven

/-!
# Tests: $2\cos(\pi/7)$ and the cubic $x^3 - x^2 - 2x + 1$

The comparison by the sign of the cubic, with the root property, locates $2\cos(\pi/7)$ strictly
between $1.8$ and $1.81$, and the hypothesis $c > 1$ cannot be dropped: at $c = 0$ the inequality
$c < 2\cos(\pi/7)$ holds but the cubic is positive.
-/

open Real

/-- $1.8 < 2\cos(\pi/7)$, since $1.8^3 - 1.8^2 - 3.6 + 1 = -0.008 < 0$. -/
example : (9 / 5 : ℝ) < 2 * cos (π / 7) :=
  (lt_two_mul_cos_pi_div_seven_iff_cubic_neg (by norm_num)).2 (by norm_num)

/-- $2\cos(\pi/7) < 1.81$: the cubic is positive at $1.81$, so $1.81 \ge 2\cos(\pi/7)$, and
$1.81$ is not a root, so the inequality is strict. -/
example : 2 * cos (π / 7) < (181 / 100 : ℝ) := by
  have hle : 2 * cos (π / 7) ≤ 181 / 100 := by
    by_contra h
    have := (lt_two_mul_cos_pi_div_seven_iff_cubic_neg (by norm_num)).1 (not_le.mp h)
    norm_num at this
  refine lt_of_le_of_ne hle fun h => ?_
  have := two_mul_cos_pi_div_seven_cubic_eq_zero
  rw [h] at this
  norm_num at this

/-- The hypothesis $c > 1$ is needed: at $c = 0$ the left side holds and the right side fails. -/
example : (0 : ℝ) < 2 * cos (π / 7) ∧ ¬ ((0 : ℝ) ^ 3 - 0 ^ 2 - 2 * 0 + 1 < 0) :=
  ⟨by have := cos_pos_of_mem_Ioo (x := π / 7) ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
      linarith,
    by norm_num⟩
