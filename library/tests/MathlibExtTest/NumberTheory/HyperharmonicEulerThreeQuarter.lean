/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HyperharmonicEulerThreeQuarter
import MathlibExt.NumberTheory.HyperharmonicEulerSumsCentralBinomOddHarmonicSubDivChooseHalfSqTsum
import MathlibExt.Analysis.SpecialFunctions.Gamma.DigammaSeriesClosedForms
import Mathlib.Tactic.NormNum

/-! # Tests for central binomial odd harmonic sums at shift three quarters -/

namespace MathlibExtTest.NumberTheory.HyperharmonicEulerThreeQuarter

open MetaMathlibExt Real

-- At depth zero and the smallest allowed p and m the two extra factors are linear.
example : ∃ q : ℚ, ∃ x ∈ eulerSumBetaPeriodAlgebra,
    ((∑' n : ℕ, ((2 * n).choose n : ℝ) /
      (4 ^ n * (n + 1 : ℝ) * (n + 3 / 4 : ℝ)) : ℝ) : ℂ) =
      q + ((π / (2 * ∫ t in (0 : ℝ)..1, (√(1 - t ^ 4))⁻¹) : ℝ) : ℂ) * x := by
  simpa using (centralBinom_oddMultipleHarmonic_div_choose_three_quarter_sum_mem
    0 1 1 one_pos one_pos).2

-- Start the sum at the first possibly nonzero term, as in the paper.
example (k : ℕ) : Summable (fun n : ℕ => ((2 * (n + k)).choose (n + k) : ℝ) *
    oddMultipleHarmonic k (n + k) /
      (4 ^ (n + k) * ((n + k + 2).choose 2 : ℝ) * (((n + k : ℕ) : ℝ) + 3 / 4) ^ 2)) :=
  (summable_nat_add_iff k).mpr (centralBinom_oddMultipleHarmonic_div_choose_three_quarter_sum_mem
    k 2 2 (by decide) (by decide)).1

-- Check the real and complex conventions for the difference of the quarter values.
example : realPsi (3 / 4) - realPsi (1 / 4) = π := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sub, ← realPsi_complex _ (by norm_num), ← realPsi_complex _ (by norm_num)]
  push_cast
  exact Complex.digamma_quarter_difference

end MathlibExtTest.NumberTheory.HyperharmonicEulerThreeQuarter
