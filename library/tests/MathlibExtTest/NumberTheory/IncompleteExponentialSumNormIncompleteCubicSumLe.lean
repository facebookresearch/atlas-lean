/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.IncompleteExponentialSumNormIncompleteCubicSumLe

namespace MathlibExtTest.NumberTheory.IncompleteExponentialSumNormIncompleteCubicSumLe

open Complex Finset MetaMathlibExt

example :
    ‖∑ x ∈ Icc (1 : ℕ) 2,
      exp (2 * Real.pi * I * ((2 * (x : ℤ) ^ 3 - (x : ℤ) ^ 2 + x : ℤ) : ℂ) / 11)‖ ≤
      1.1 * (2 : ℝ) ^ ((1 : ℝ) / 4) *
          (11 : ℝ) ^ ((1 : ℝ) / 4 + 1.0661 / Real.log (Real.log 11) / 4) *
        Real.log 11 ^ ((1 : ℝ) / 4) := by
  have h : (2 : ℝ) < Real.sqrt (11 / 2) := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  simpa only [neg_mul, one_mul, sub_eq_add_neg, Nat.cast_ofNat] using
    (norm_incomplete_cubic_sum_le 11 (by decide) (by decide) 2 (-1) 1 (by decide) 2 (by decide)).1 h

example :
    ‖∑ x ∈ Icc (1 : ℕ) 7,
      exp (2 * Real.pi * I * ((2 * (x : ℤ) ^ 3 - (x : ℤ) ^ 2 + x : ℤ) : ℂ) / 11)‖ ≤
      1.38 * (1 + 11 / (7 : ℝ) ^ 2) ^ ((1 : ℝ) / 4) * (7 : ℝ) ^ ((3 : ℝ) / 4) *
          (11 : ℝ) ^ (1.0661 / Real.log (Real.log 11) / 2) *
        Real.log 11 ^ ((1 : ℝ) / 4) := by
  have h : Real.sqrt (11 / 2) < (7 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  simpa only [neg_mul, one_mul, sub_eq_add_neg, Nat.cast_ofNat] using
    (norm_incomplete_cubic_sum_le 11 (by decide) (by decide) 2 (-1) 1 (by decide) 7 (by decide)).2 h
      (by decide)

end MathlibExtTest.NumberTheory.IncompleteExponentialSumNormIncompleteCubicSumLe
