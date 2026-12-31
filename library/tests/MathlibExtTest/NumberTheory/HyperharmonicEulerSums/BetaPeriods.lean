/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HyperharmonicEulerSums.BetaPeriods
import Mathlib.Tactic.NormNum

/-! # Tests for hyperharmonic Euler sums as beta values times polygamma values -/

namespace MathlibExtTest.NumberTheory.HyperharmonicEulerSums.BetaPeriods

open MetaMathlibExt Real

-- Only one of the two parameters has to be less than one: here the order is `1 - 2 = -1`.
example (k p : ℕ) : Summable (fun n : ℕ =>
    generalizedHyperharmonic n k (1 - (2 : ℝ)) / ((n : ℂ) + (1 / 2 : ℝ)) ^ (p + 1)) := by
  obtain ⟨_, _, h⟩ := exists_hasSum_generalizedHyperharmonic_eq_beta_mul ⊤ (a := 1 / 2) (b := 2)
    (by norm_num) (by norm_num) (by norm_num) (fun _ _ _ => Algebra.mem_top) k p
  exact h.summable

-- Euler's constant is added to the digamma value only, not to its derivatives.
example : Complex.digamma (1 / 4) + eulerMascheroniConstant ∈ eulerSumBetaPeriodAlgebra := by
  simpa using polygamma_quarters_mem_eulerSumBetaPeriodAlgebra 0 (z := 1 / 4) (by simp)

example : deriv Complex.digamma (3 / 4) ∈ eulerSumBetaPeriodAlgebra := by
  simpa using polygamma_quarters_mem_eulerSumBetaPeriodAlgebra 1 (z := 3 / 4) (by simp)

-- The lemniscate constant cancels in the product of the two beta values.
example : Gamma (1 / 4) * Gamma (1 / 2) / Gamma (1 / 4 + 1 / 2) *
    (Gamma (3 / 4) * Gamma (1 / 2) / Gamma (3 / 4 + 1 / 2)) = 4 * π := by
  have h : Gamma (1 / 4) * Gamma (1 / 2) / Gamma (1 / 4 + 1 / 2) ≠ 0 :=
    (div_pos (mul_pos (Gamma_pos_of_pos (by norm_num)) (Gamma_pos_of_pos (by norm_num)))
      (Gamma_pos_of_pos (by norm_num))).ne'
  rw [beta_quarters_eq_lemniscate.1] at h ⊢
  rw [beta_quarters_eq_lemniscate.2]
  have h' := right_ne_zero_of_mul h
  generalize (2 * ∫ t in (0 : ℝ)..1, (√(1 - t ^ 4))⁻¹) = w at h' ⊢
  field_simp
  norm_num

end MathlibExtTest.NumberTheory.HyperharmonicEulerSums.BetaPeriods
