/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.FixedPointsKPermutationsMean

/-!
# Tests for the total number of fixed points at a given cycle count
-/

open MetaMathlibExt

-- The three transpositions of a three-element set have one fixed point each.
example : ∑ j ∈ Finset.range 3, j * kPermFixedPointCount 3 2 j = 3 := by
  rw [sum_mul_kPermFixedPointCount (by norm_num)]
  decide

-- With no elements there is nothing to count, for every positive cycle count.
example (k : ℕ) : ∑ j ∈ Finset.range (k + 2), j * kPermFixedPointCount 0 (k + 1) j = 0 := by
  rw [sum_mul_kPermFixedPointCount (Nat.le_add_left 1 k), zero_mul]

-- The hypothesis `1 ≤ k` is needed: at `n = 1` and `k = 0` the left side is `0`, while the right
-- side, with `0 - 1` truncated to `0`, is `1`.
example : ∑ j ∈ Finset.range (0 + 1), j * kPermFixedPointCount 1 0 j ≠
    1 * Nat.stirlingFirst (1 - 1) (0 - 1) := by
  simp
