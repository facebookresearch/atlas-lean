/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HyperharmonicEulerSumsHyperharmonicEulerSumHalfHalfMemPiMul

/-!
# Tests for hyperharmonic Euler sums with half-integer parameter and shift
-/

namespace MathlibExtTest.NumberTheory.HyperharmonicEulerSumsHyperharmonicEulerSumHalfHalfMemPiMul

open MetaMathlibExt

example :
    Summable (fun n : ℕ => generalizedHyperharmonic (n + 2) 2 (3 / 2) /
        (((n + 2 : ℕ) : ℂ) + (-5 / 2)) ^ (2 : ℤ)) ∧
      ∃ x ∈ eulerSumPeriodAlgebra,
        hyperharmonicEulerSum 2 (3 / 2) 2 (-5 / 2) = Real.pi * x := by
  have hr : (((1 : ℤ) : ℂ) + 1 / 2) = 3 / 2 := by norm_num
  have ha : (((-3 : ℤ) : ℂ) + 1 / 2) = -5 / 2 := by norm_num
  simpa only [hr, ha] using hyperharmonicEulerSum_half_half_mem_pi_mul 2 1 (-3) 2 (by decide)

example :
    Summable (fun n : ℕ => generalizedHyperharmonic (n + 1) 1 (-3 / 2) /
        (((n + 1 : ℕ) : ℂ) + (3 / 2)) ^ (-1 : ℤ)) ∧
      ∃ x ∈ eulerSumPeriodAlgebra,
        hyperharmonicEulerSum 1 (-3 / 2) (-1) (3 / 2) = Real.pi * x := by
  have hr : (((-2 : ℤ) : ℂ) + 1 / 2) = -3 / 2 := by norm_num
  have ha : (((1 : ℤ) : ℂ) + 1 / 2) = 3 / 2 := by norm_num
  simpa only [hr, ha] using hyperharmonicEulerSum_half_half_mem_pi_mul 1 (-2) 1 (-1) (by decide)

end MathlibExtTest.NumberTheory.HyperharmonicEulerSumsHyperharmonicEulerSumHalfHalfMemPiMul
