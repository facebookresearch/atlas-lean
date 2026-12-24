/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HyperharmonicEulerSumsCentralBinomOddMultipleHarmonicDivChooseSumMemEulerSumPeriodAlgebra
/-!
# Tests for central binomial odd harmonic sums in the period algebra
-/

open MetaMathlibExt

-- The positive shift coincides with one of the binomial denominator's shifts.
example : Summable (fun n : ℕ => ((2 * n).choose n : ℝ) * oddMultipleHarmonic 0 n /
        (4 ^ n * ((n + 2).choose 2 : ℝ) * ((n : ℝ) + (2 : ℤ)) ^ (3 : ℕ))) :=
  (centralBinom_oddMultipleHarmonic_div_choose_sum_mem_eulerSumPeriodAlgebra
    0 3 2 (by decide) (by decide) 2 (by decide)).1

-- At the negative shift, the pole at n = 1 lies below the support of depth two.
example : (((∑' n : ℕ, ((2 * n).choose n : ℝ) * oddMultipleHarmonic 2 n /
        (4 ^ n * ((n + 2).choose 2 : ℝ) * ((n : ℝ) + (-1 : ℤ)) ^ (2 : ℕ))) : ℝ) : ℂ) ∈
        eulerSumPeriodAlgebra :=
  (centralBinom_oddMultipleHarmonic_div_choose_sum_mem_eulerSumPeriodAlgebra
    2 2 2 (by decide) (by decide) (-1) (by decide)).2

-- Shift zero suppresses the singular term at the initial index.
example : Summable (fun n : ℕ => ((2 * n).choose n : ℝ) * oddMultipleHarmonic 1 n /
        (4 ^ n * ((n + 1).choose 1 : ℝ) * (n : ℝ))) := by
  simpa using (centralBinom_oddMultipleHarmonic_div_choose_sum_mem_eulerSumPeriodAlgebra
    1 1 1 (by decide) (by decide) 0 (by decide)).1
