/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.RealSumProductExponentBloomLowerBoundHolds

/-! # Tests for Bloom's lower bound -/

namespace MathlibExtTest.Combinatorics.RealSumProductExponentBloomLowerBoundHolds

open Filter MathlibExt.Combinatorics.RealSumProductExponentWanted

-- Every exponent strictly below the bound works uniformly for sufficiently large sets.
example {t : ℝ} (ht : t < 1270 / 951) :
    ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ, A.card = n → t < sumProductRatio A := by
  have h : (1270 : ℝ) / 951 ≤ sumProductExponent := bloomLowerBound_holds
  rw [sumProductExponent_eq_liminf_add_two, liminf_nat_add sumProductLevelMinimum 2] at h
  filter_upwards [eventually_lt_of_lt_liminf (ht.trans_le h)
    sumProductLevelMinimum_isBoundedUnder_ge] with n hn A hA
  exact hn.trans_le (hA ▸ sumProductLevelMinimum_le_sumProductRatio A)

end MathlibExtTest.Combinatorics.RealSumProductExponentBloomLowerBoundHolds
