/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HyperharmonicEulerSumsCentralBinomOddMultipleHarmonicDivChooseQuarterSumMem

/-!
# Tests for reciprocal-binomial weighted odd harmonic sums at one quarter
-/

namespace MathlibExtTest.NumberTheory.QuarterBinomial

open MetaMathlibExt

-- The depth-zero, smallest positive weight and exponent case has no harmonic factor.
example : Summable (fun n : ℕ => ((2 * n).choose n : ℝ) /
    (4 ^ n * (n + 1 : ℝ) * ((n : ℝ) + 1 / 4))) := by
  simpa using (centralBinom_oddMultipleHarmonic_div_choose_quarter_sum_mem
    0 1 1 (by decide) (by decide)).1

-- In contrast to a binomial in the numerator, the weight index may exceed the exponent.
private noncomputable def depthTwo (n : ℕ) : ℝ :=
  ((2 * n).choose n : ℝ) * oddMultipleHarmonic 2 n /
    (4 ^ n * ((n + 3).choose 3 : ℝ) * ((n : ℝ) + 1 / 4) ^ 2)

example : ∃ q : ℚ, ∃ x ∈ eulerSumBetaPeriodAlgebra, HasSum (fun n => (depthTwo n : ℂ))
    (q + (((2 * ∫ t in (0 : ℝ)..1, (Real.sqrt (1 - t ^ 4))⁻¹) : ℝ) : ℂ) * x) := by
  obtain ⟨hs, q, x, hx, he⟩ := centralBinom_oddMultipleHarmonic_div_choose_quarter_sum_mem
    2 2 3 (by decide) (by decide)
  refine ⟨q, x, hx, ?_⟩
  rw [← he, Complex.ofReal_tsum]
  exact (Complex.summable_ofReal.mpr hs).hasSum

end MathlibExtTest.NumberTheory.QuarterBinomial
