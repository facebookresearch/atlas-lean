/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HyperharmonicEulerSumsCentralBinomOddMultipleHarmonicDivChooseHalfSumMem

/-!
# Tests for central binomial odd harmonic sums at half-integer shifts
-/

namespace MathlibExtTest.NumberTheory
namespace HyperharmonicEulerSumsCentralBinomOddMultipleHarmonicDivChooseHalfSumMem

open MetaMathlibExt

noncomputable section

private def cubicTerm (n : ℕ) : ℝ :=
  ((2 * n).choose n : ℝ) * oddMultipleHarmonic 2 n /
    (4 ^ n * ((n + 2).choose 2 : ℝ) * ((n : ℝ) - 5 / 2) ^ 3)

private lemma cubicShift : (((-3 : ℤ) : ℝ) + 1 / 2) = -(5 / 2) := by
  norm_num

example : Summable cubicTerm := by
  unfold cubicTerm
  simpa only [sub_eq_add_neg, cubicShift] using
    (centralBinom_oddMultipleHarmonic_div_choose_half_sum_mem 2 3 2 (by decide) (by decide) (-3)).1

example : ∃ q : ℚ, ∃ x ∈ eulerSumPeriodAlgebra,
    (↑(∑' n, cubicTerm n) : ℂ) = q + Real.pi * x := by
  simpa only [cubicTerm, sub_eq_add_neg, cubicShift] using
    (centralBinom_oddMultipleHarmonic_div_choose_half_sum_mem 2 3 2 (by decide) (by decide) (-3)).2

example :
    Summable (fun n : ℕ => ((2 * n).choose n : ℝ) /
      (4 ^ n * ((n + 2).choose 2 : ℝ) * ((n : ℝ) + 3 / 2))) := by
  have h := (centralBinom_oddMultipleHarmonic_div_choose_half_sum_mem
    0 1 2 (by decide) (by decide) 1).1
  norm_num [show (1 + 1 / 2 : ℝ) = 3 / 2 by norm_num] at h
  exact h

end

end HyperharmonicEulerSumsCentralBinomOddMultipleHarmonicDivChooseHalfSumMem
end MathlibExtTest.NumberTheory
