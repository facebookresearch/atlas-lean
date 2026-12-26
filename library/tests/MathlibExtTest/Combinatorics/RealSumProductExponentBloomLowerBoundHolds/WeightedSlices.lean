/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.RealSumProductExponentBloomLowerBoundHolds.WeightedSlices

/-! # Product weights on two dilations -/

open MathlibExt.Combinatorics.RealSumProductExponentWanted
open scoped Pointwise

-- Both factors contribute for each of the two dilations.
example : productWeight {1, -1} {1, -1} 1 = 4 := by
  unfold productWeight
  have h : (1 : ℝ) ≠ -1 := ne_of_gt (neg_one_lt_zero.trans zero_lt_one)
  rw [Finset.sum_insert (by simpa using h), Finset.sum_singleton]
  norm_num [Finset.mul_def, Finset.inv_def, Finset.filter_insert, Finset.filter_singleton,
    Finset.card_insert_of_notMem, h, Ne.symm h]
