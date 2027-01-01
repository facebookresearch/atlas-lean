/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The number $2\cos(\pi/7)$ and the cubic $x^3 - x^2 - 2x + 1$

The real number $r = 2\cos(\pi/7)$ is a root of $x^3 - x^2 - 2x + 1$, and for $c > 1$ the
inequality $c < r$ holds exactly when $c^3 - c^2 - 2c + 1 < 0$.

## Main results

- `Real.two_mul_cos_pi_div_seven_cubic_eq_zero`: $(2\cos(\pi/7))^3 - (2\cos(\pi/7))^2 -
  2 \cdot 2\cos(\pi/7) + 1 = 0$.
- `Real.lt_two_mul_cos_pi_div_seven_iff_cubic_neg`: for $c > 1$, $c < 2\cos(\pi/7)$ if and only if
  $c^3 - c^2 - 2c + 1 < 0$.
-/

@[expose] public section

namespace Real

/-- **$2\cos(\pi/7)$ is a root of $x^3 - x^2 - 2x + 1$.** The real number $r = 2\cos(\pi/7)$
satisfies $r^3 - r^2 - 2r + 1 = 0$. -/
theorem two_mul_cos_pi_div_seven_cubic_eq_zero :
    (2 * cos (π / 7)) ^ 3 - (2 * cos (π / 7)) ^ 2 - 2 * (2 * cos (π / 7)) + 1 = 0 := by
  have h3 : cos (3 * (π / 7)) = 4 * cos (π / 7) ^ 3 - 3 * cos (π / 7) := cos_three_mul _
  have h2 : cos (2 * (π / 7)) = 2 * cos (π / 7) ^ 2 - 1 := cos_two_mul _
  have h4 : cos (2 * (2 * (π / 7))) = 2 * cos (2 * (π / 7)) ^ 2 - 1 := cos_two_mul _
  have h43 : cos (2 * (2 * (π / 7))) = -cos (3 * (π / 7)) := by
    rw [← cos_pi_sub]
    congr 1
    ring
  have hpos : 0 < cos (π / 7) :=
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hprod : (cos (π / 7) + 1) *
      (8 * cos (π / 7) ^ 3 - 4 * cos (π / 7) ^ 2 - 4 * cos (π / 7) + 1) = 0 := by
    rw [h43, h2, h3] at h4
    linear_combination -h4
  have hcub := (mul_eq_zero.mp hprod).resolve_left (by linarith)
  linear_combination hcub

/-- **Comparison with $2\cos(\pi/7)$ by the sign of a cubic.** Let $c$ be a real number with
$c > 1$. Then $c < 2\cos(\pi/7)$ if and only if $c^3 - c^2 - 2c + 1 < 0$. -/
theorem lt_two_mul_cos_pi_div_seven_iff_cubic_neg {c : ℝ} (hc : 1 < c) :
    c < 2 * cos (π / 7) ↔ c ^ 3 - c ^ 2 - 2 * c + 1 < 0 := by
  have hr := two_mul_cos_pi_div_seven_cubic_eq_zero
  have hlt : cos (π / 4) < cos (π / 7) :=
    cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos]) (by linarith [pi_pos])
  rw [cos_pi_div_four] at hlt
  have hs : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hs0 : 0 < √2 := by positivity
  have hr2 : 2 < (2 * cos (π / 7)) ^ 2 := by nlinarith
  have hr1 : 1 < 2 * cos (π / 7) := by nlinarith
  have key : c ^ 3 - c ^ 2 - 2 * c + 1 = (c - 2 * cos (π / 7)) *
      ((c ^ 2 - 1) + (2 * cos (π / 7) - 1) * (c - 1) + ((2 * cos (π / 7)) ^ 2 - 2)) := by
    linear_combination hr
  have hq : 0 < (c ^ 2 - 1) + (2 * cos (π / 7) - 1) * (c - 1) + ((2 * cos (π / 7)) ^ 2 - 2) := by
    nlinarith
  rw [key]
  constructor
  · intro h
    exact mul_neg_of_neg_of_pos (by linarith) hq
  · intro h
    by_contra h'
    have := mul_nonneg (sub_nonneg.2 (not_lt.mp h')) hq.le
    linarith

end Real
