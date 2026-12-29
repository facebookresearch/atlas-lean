/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.RealSumProductExponentRudnevStevensLowerBoundHolds

/-! # Tests for the Rudnev–Stevens lower bound -/

namespace MathlibExtTest.Combinatorics.RealSumProductExponentRudnevStevensLowerBoundHolds

open Filter MathlibExt.Combinatorics.RealSumProductExponentWanted

-- The bound improves on 4/3 for all sets of sufficiently large cardinality.
example : ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ, A.card = n →
    (4 : ℝ) / 3 + 1 / 1167 < sumProductRatio A := by
  have h := rudnevStevensLowerBound_holds
  change (1558 : ℝ) / 1167 ≤ sumProductExponent at h
  have hlt : (4 : ℝ) / 3 + 1 / 1167 < sumProductExponent :=
    (by norm_num : (4 : ℝ) / 3 + 1 / 1167 < 1558 / 1167).trans_le h
  rw [sumProductExponent_eq_liminf_add_two, liminf_nat_add sumProductLevelMinimum 2] at hlt
  filter_upwards [eventually_lt_of_lt_liminf hlt sumProductLevelMinimum_isBoundedUnder_ge]
    with n hn A hA
  exact hn.trans_le (hA ▸ sumProductLevelMinimum_le_sumProductRatio A)

end MathlibExtTest.Combinatorics.RealSumProductExponentRudnevStevensLowerBoundHolds
