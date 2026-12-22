/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HyperharmonicEulerSumsChooseCentralBinomOddMultipleHarmonicThreeQuarterSumMem

open MetaMathlibExt Real

example :
    ∃ x ∈ eulerSumBetaPeriodAlgebra,
      HasSum (fun n : ℕ => (((n : ℝ) * ((2 * n).choose n : ℝ) * oddMultipleHarmonic 2 n /
        (4 ^ n * ((n : ℝ) + 3 / 4) ^ 2) : ℝ) : ℂ))
        (((π / (2 * ∫ t in (0 : ℝ)..1, (Real.sqrt (1 - t ^ 4))⁻¹) : ℝ) : ℂ) * x) := by
  obtain ⟨hs, x, hx, he⟩ :=
    choose_centralBinom_oddMultipleHarmonic_three_quarter_sum_mem 2 2 1 (by decide)
  refine ⟨x, hx, ?_⟩
  rw [← he]
  simpa only [Nat.choose_one_right] using Complex.hasSum_ofReal.mpr hs.hasSum
