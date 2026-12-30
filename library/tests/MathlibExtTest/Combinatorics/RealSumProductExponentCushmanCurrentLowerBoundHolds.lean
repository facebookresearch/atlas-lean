/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.RealSumProductExponentCushmanCurrentLowerBoundHolds

/-! # Tests for Cushman's sum-product lower bound -/

namespace MathlibExtTest.Combinatorics.RealSumProductExponentCushmanCurrentLowerBoundHolds

open Filter MathlibExt.Combinatorics.RealSumProductExponentWanted

example : ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ, A.card = n →
    (1270 : ℝ) / 951 < sumProductRatio A := by
  have h : (4 : ℝ) / 3 + 10 / 4407 ≤ sumProductExponent := cushmanCurrentLowerBound_holds
  have h' : (1270 : ℝ) / 951 < sumProductExponent :=
    (by norm_num : (1270 : ℝ) / 951 < 4 / 3 + 10 / 4407).trans_le h
  rw [sumProductExponent_eq_liminf_add_two, liminf_nat_add sumProductLevelMinimum 2] at h'
  filter_upwards [eventually_lt_of_lt_liminf h' sumProductLevelMinimum_isBoundedUnder_ge]
    with n hn A hA
  exact hn.trans_le (hA ▸ sumProductLevelMinimum_le_sumProductRatio A)

-- A single positive constant works for all nonempty finite sets, including singletons.
example (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ A : Finset ℝ, A.Nonempty →
      K * (A.card : ℝ) ^ (1962 / 1469 - ε) ≤ (sumProductMaxCard A : ℝ) := by
  have h : (4 : ℝ) / 3 + 10 / 4407 ≤ sumProductExponent := cushmanCurrentLowerBound_holds
  have hs : (1962 : ℝ) / 1469 - ε ≤ sumProductExponent - ε := by linarith only [h]
  obtain ⟨K, hK, hg⟩ := HasUniformSumProductLowerGrowth.exists_constant
    (s := sumProductExponent) isGreatest_hasUniformSumProductLowerGrowth.1 hε
  refine ⟨K, hK, fun A hA => ?_⟩
  have hn : (1 : ℝ) ≤ A.card := Nat.one_le_cast.mpr hA.card_pos
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn hs) hK.le).trans
    (hg A hA)

end MathlibExtTest.Combinatorics.RealSumProductExponentCushmanCurrentLowerBoundHolds
