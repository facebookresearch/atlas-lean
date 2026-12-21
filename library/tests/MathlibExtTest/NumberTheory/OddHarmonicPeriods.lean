/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OddHarmonicPeriods

open MetaMathlibExt

-- The depth-zero, first-power endpoint includes the constant term.
example : Summable (fun n : ℕ => ((2 * n).choose n : ℝ) / (4 ^ n * (n + 1 : ℝ))) := by
  simpa only [oddMultipleHarmonic_zero, mul_one, Int.cast_one, pow_one] using
    (centralBinom_oddMultipleHarmonic_sum_mem_eulerSumPeriodAlgebra 0 1 (by decide) 1
      (by decide)).1

-- At shift zero, the n = 0 term vanishes and the other denominators are nonzero.
example : ((∑' n : ℕ, ((2 * n).choose n : ℝ) * oddMultipleHarmonic 1 n /
    (4 ^ n * (n : ℝ)) : ℝ) : ℂ) ∈ eulerSumPeriodAlgebra := by
  simpa only [Int.cast_zero, add_zero, pow_one] using
    (centralBinom_oddMultipleHarmonic_sum_mem_eulerSumPeriodAlgebra 1 1 (by decide) 0
      (by decide)).2

-- At the smallest permitted shift for depth two the pole is at n = 1, below the depth.
example : ((∑' n : ℕ, ((2 * n).choose n : ℝ) * oddMultipleHarmonic 2 n /
    (4 ^ n * ((n : ℝ) - 1) ^ 3) : ℝ) : ℂ) ∈ eulerSumPeriodAlgebra := by
  simpa only [Int.cast_neg, Int.cast_one, sub_eq_add_neg] using
    (centralBinom_oddMultipleHarmonic_sum_mem_eulerSumPeriodAlgebra 2 3 (by decide) (-1)
      (by decide)).2
