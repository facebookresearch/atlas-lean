/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.WeightedOddHarmonicPeriods

open MetaMathlibExt

-- At the least shift for depth two, the weight n is nonzero at the pole n = 1.
example : ∃ s : ℝ, (s : ℂ) ∈ eulerSumPeriodAlgebra ∧
    HasSum (fun n : ℕ => (n : ℝ) * ((2 * n).choose n : ℝ) * oddMultipleHarmonic 2 n /
      (4 ^ n * ((n : ℝ) - 1) ^ 2)) s := by
  obtain ⟨hs, hmem⟩ := choose_centralBinom_oddMultipleHarmonic_sum_mem_eulerSumPeriodAlgebra
    2 2 1 (by decide) (-1) (by decide)
  refine ⟨_, hmem, ?_⟩
  simpa only [Nat.choose_one_right, Int.cast_neg, Int.cast_one, sub_eq_add_neg] using hs.hasSum

-- A quadratic weight at depth zero with the smallest admissible exponent.
example : Summable (fun n : ℕ => (n.choose 2 : ℝ) * ((2 * n).choose n : ℝ) /
    (4 ^ n * ((n : ℝ) + 1) ^ 3)) := by
  simpa only [oddMultipleHarmonic_zero, mul_one, Int.cast_one] using
    (choose_centralBinom_oddMultipleHarmonic_sum_mem_eulerSumPeriodAlgebra
      0 3 2 (by decide) 1 (by decide)).1
