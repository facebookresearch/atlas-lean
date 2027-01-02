/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.IncompleteExponentialSumLogarithmicDivisorMean.Smoothing

open MetaMathlibExt.LogarithmicDivisorMean Finset Real

-- A unit jump: the centered fractional part at the integer is negative, not zero.
example (j : ℤ) : |∑ _i ∈ range 1, (Int.fract (j : ℝ) - 1 / 2)| ≤
    1 / 2 + (4 * √(1 / π) + 3 * 0) / π := by
  have h := abs_sum_fract_sub_half (range 1) (fun _ => (j : ℝ)) (h := 1) (b := 1) (c := 0)
    zero_lt_one zero_le_one le_rfl (by
      intro q hq
      have h₁ : (1 : ℝ) ≤ q := by exact_mod_cast hq
      simp only [sum_range_one, one_mul, zero_div, add_zero]
      rw [show 2 * (π : ℂ) * Complex.I * ((q * (j : ℝ) : ℝ) : ℂ) =
        (((q : ℤ) * j : ℤ) : ℂ) * (2 * π * Complex.I) by push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I, norm_one]
      exact le_sqrt_of_sq_le (by linarith))
  simpa only [card_range, Nat.cast_one, one_mul, mul_one] using h
