/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OddHarmonicHalfShiftPeriods

open MetaMathlibExt
open scoped Real

-- At the first negative shift the n = 0 term is negative and does not vanish.
example : Summable (fun n : ℕ => ((2 * n).choose n : ℝ) / (4 ^ n * ((n : ℝ) - 1 / 2))) := by
  have h := (choose_centralBinom_oddMultipleHarmonic_half_sum_mem_pi_mul 0 1 0 (by decide) (-1)).1
  norm_num [show (-1 : ℝ) + 1 / 2 = -(1 / 2) by norm_num, sub_eq_add_neg] at h ⊢
  exact h

-- A nonconstant weight at the smallest admissible exponent, with positive depth and shift.
example : ∃ x ∈ eulerSumPeriodAlgebra,
    ((∑' n : ℕ, (n : ℝ) * ((2 * n).choose n : ℝ) * oddMultipleHarmonic 2 n /
      (4 ^ n * ((n : ℝ) + 3 / 2) ^ 2) : ℝ) : ℂ) = π * x := by
  simpa only [Int.cast_one, Nat.choose_one_right, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] using
    (choose_centralBinom_oddMultipleHarmonic_half_sum_mem_pi_mul 2 2 1 (by decide) 1).2

-- Depth one at the central shift, where the term at n = 0 vanishes.
example : ∃ x ∈ eulerSumPeriodAlgebra,
    ((∑' n : ℕ, ((2 * n).choose n : ℝ) * oddMultipleHarmonic 1 n /
      (4 ^ n * ((n : ℝ) + 1 / 2)) : ℝ) : ℂ) = π * x := by
  simpa only [Nat.choose_zero_right, Nat.cast_one, one_mul, Int.cast_zero, zero_add,
    pow_one] using (choose_centralBinom_oddMultipleHarmonic_half_sum_mem_pi_mul 1 1 0
      (by decide) 0).2
