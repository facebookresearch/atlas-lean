/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HyperharmonicEulerSumsCentralBinomOddMultipleHarmonicQuarterMulMemPiMul
import MathlibExt.NumberTheory.HyperharmonicEulerSumsCentralBinomOddHarmonicSubDivChooseHalfSqTsum
import Mathlib.Tactic.NormNum

/-!
# Tests for quarter-shift central binomial sums

Check the depth-zero product at the smallest exponent and the two distinct series at
unequal positive depths. The empty rising product also tests the coefficient bound.
-/

open MetaMathlibExt MetaMathlibExt.hyperharmonicEulerSum_duality Real

example : ∃ x ∈ eulerSumBetaPeriodAlgebra,
    ((∑' n : ℕ, ((2 * n).choose n : ℝ) / (4 ^ n * ((n : ℝ) + 1 / 4)) : ℝ) : ℂ) *
      ((∑' n : ℕ, ((2 * n).choose n : ℝ) / (4 ^ n * ((n : ℝ) + 3 / 4)) : ℝ) : ℂ) = π * x := by
  simpa only [oddMultipleHarmonic_zero, mul_one, pow_one] using
    (centralBinom_oddMultipleHarmonic_quarter_mul_mem_pi_mul 0 0 1 1 (by decide) (by decide)).2.2

example : Summable (fun n : ℕ => ((2 * n).choose n : ℝ) * oddMultipleHarmonic 1 n /
      (4 ^ n * ((n : ℝ) + 1 / 4) ^ 2)) ∧
    Summable (fun n : ℕ => ((2 * n).choose n : ℝ) * oddMultipleHarmonic 2 n /
      (4 ^ n * ((n : ℝ) + 3 / 4))) := by
  have h := centralBinom_oddMultipleHarmonic_quarter_mul_mem_pi_mul 1 2 2 1 (by decide) (by decide)
  exact ⟨h.1, by simpa only [pow_one] using h.2.1⟩

example (z : ℂ) (ε : ℝ) : boundary z 0 0 0 = 1 ∧ majorant z 0 ε 0 = 1 := by
  simp [boundary, rising, majorant]

example : realBeta 1 1 = 1 := by
  norm_num [realBeta, Real.Gamma_one, Real.Gamma_two]
