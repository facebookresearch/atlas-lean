/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HyperharmonicEulerSumsChooseCentralBinomOddMultipleHarmonicQuarterSumMem

open MetaMathlibExt

example :
    ∃ x ∈ eulerSumBetaPeriodAlgebra,
      HasSum (fun n : ℕ => ((((n + 2 : ℕ) : ℝ) * ((2 * (n + 2)).choose (n + 2) : ℝ) *
        oddMultipleHarmonic 2 (n + 2) /
        (4 ^ (n + 2) * (((n + 2 : ℕ) : ℝ) + 1 / 4) ^ 3) : ℝ) : ℂ))
        (((2 * ∫ t in (0 : ℝ)..1, (Real.sqrt (1 - t ^ 4))⁻¹ : ℝ) : ℂ) * x) := by
  obtain ⟨hs, x, hx, he⟩ := choose_centralBinom_oddMultipleHarmonic_quarter_sum_mem 2 3 1
    (by decide)
  refine ⟨x, hx, ?_⟩
  rw [← he]
  have htail := (hasSum_nat_add_iff' 2).mpr (Complex.hasSum_ofReal.mpr hs.hasSum)
  simpa only [Nat.choose_one_right, Finset.sum_range_succ, Finset.sum_range_zero,
    oddMultipleHarmonic_of_lt (by decide : 0 < 2), oddMultipleHarmonic_of_lt (by decide : 1 < 2),
    mul_zero, zero_div, Complex.ofReal_zero, add_zero, sub_zero] using htail
