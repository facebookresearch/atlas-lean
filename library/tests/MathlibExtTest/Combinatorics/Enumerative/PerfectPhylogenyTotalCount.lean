/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.PerfectPhylogenyTotalCount

/-! # Tests for perfect phylogenies counted by sample size -/

open MathlibExt.Biology.Phylogenetics.TreeCount.PerfectPhylogeny

example : PowerSeries.coeff 0 totalCountSeries = 0 := by
  rw [coeff_totalCountSeries, totalCount_zero, Nat.cast_zero]

-- At size two there is one single leaf and one pair of identical leaves.
private theorem size_two : totalCount 2 = 2 := by
  have h := totalCount_eq_sum 2 le_rfl
  norm_num [show Even (2 : ℕ) by decide] at h
  exact_mod_cast h

-- The odd case has no diagonal contribution.
example : PowerSeries.coeff 3 totalCountSeries = 3 := by
  rw [coeff_totalCountSeries, totalCount_eq_sum 3 (by decide),
    show Finset.Icc 1 (3 - 1) = {1, 2} from rfl, Finset.sum_pair (by decide)]
  norm_num [size_two, show ¬ Even (3 : ℕ) by decide]

-- The second coefficient also counts the two possible leaf counts separately.
example : totalCount 2 = count 2 1 + count 2 2 := by
  rw [totalCount_eq_sum_count, show Finset.Icc 1 2 = {1, 2} from rfl, Finset.sum_pair (by decide)]

example : (totalCountSeries - ((1 / 2 : ℚ) • totalCountSeries ^ 2 +
    (1 / 2 : ℚ) • PowerSeries.expand 2 two_ne_zero totalCountSeries)) * (1 - PowerSeries.X) =
    PowerSeries.X := by
  conv_lhs => lhs; lhs; rw [totalCountSeries_eq]
  rw [add_sub_cancel_left, mul_assoc, PowerSeries.inv_mul_cancel _ (by simp), mul_one]
