/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GcdSumMeanSquareGcdSumMeanPowErrorIntegralLe
import Mathlib.Tactic.NormNum

/-! # Integrated error bound for the third moment -/

namespace MathlibExtTest.NumberTheory.GcdSumMeanSquareGcdSumMeanPowErrorIntegralLe

open MetaMathlibExt Polynomial

example (hRH : RiemannHypothesis) :
    ∃ P : ℝ[X], ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      |∫ u in (1 : ℝ)..T,
          (∑ n ∈ Finset.Icc 1 ⌊u⌋₊, gcdSumMean n ^ 3 - u * P.eval (Real.log u))| ≤
        C * T ^ (23 / 16 : ℝ) * Real.exp (3 * Real.log T / Real.log (Real.log T)) := by
  obtain ⟨P, hP⟩ := gcdSumMean_pow_error_integral_le hRH 3 (by norm_num)
  have hη : ((4 : ℝ) ^ 3 - 3 ^ 3 - (((2 : ℕ) ^ 3).choose 2 : ℕ)) / 2 ^ 3 +
      1 / 2 ^ (3 + 1) + 1 ≤ 3 := by
    norm_num [Nat.choose]
  refine ⟨P, ?_⟩
  convert hP 3 hη using 6
  norm_num

end MathlibExtTest.NumberTheory.GcdSumMeanSquareGcdSumMeanPowErrorIntegralLe
