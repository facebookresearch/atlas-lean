/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.DiagonalSequencesCardDiagonalClassFilterCardPartsEqOfLt

namespace MathlibExtTest.Combinatorics.Enumerative.Partition.DiagonalSequencesCardDiagonalClassFilterCardPartsEqOfLt

open MetaMathlibExt

-- The paper's running example `(7, 7, 4, 1, 1, 1)` has diagonal sequence
-- `(1, 2, 3, 4, 4, 4, 2, 1)`, so `q = 4` and `L = 8`; twelve partitions of its class have six
-- parts.
example : ((diagonalClass (Nat.Partition.ofMultiset {7, 7, 4, 1, 1, 1})).filter
    fun β => β.parts.card = 6).card = 12 := by
  rw [card_diagonalClass_filter_card_parts_eq_of_lt _ 4 8 6 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)]
  decide +kernel

-- The drop of the running example at `5` is zero, so no partition of its class has five parts.
example : ((diagonalClass (Nat.Partition.ofMultiset {7, 7, 4, 1, 1, 1})).filter
    fun β => β.parts.card = 5).card = 0 := by
  rw [card_diagonalClass_filter_card_parts_eq_of_lt _ 4 8 5 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)]
  decide +kernel

-- At `k = L = 8` the last product is empty.
example : ((diagonalClass (Nat.Partition.ofMultiset {7, 7, 4, 1, 1, 1})).filter
    fun β => β.parts.card = 8).card = 12 := by
  rw [card_diagonalClass_filter_card_parts_eq_of_lt _ 4 8 8 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)]
  decide +kernel

-- Past the last nonzero diagonal no partition of the class has that many parts.
example : ((diagonalClass (Nat.Partition.ofMultiset {7, 7, 4, 1, 1, 1})).filter
    fun β => β.parts.card = 9).card = 0 := by
  rw [card_diagonalClass_filter_card_parts_eq_of_lt _ 4 8 9 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)]
  decide +kernel

-- The class of `(3, 1)` has one partition with three parts, `(2, 1, 1)`.
example : ((diagonalClass (Nat.Partition.ofMultiset {3, 1})).filter
    fun β => β.parts.card = 3).card = 1 := by
  rw [card_diagonalClass_filter_card_parts_eq_of_lt _ 2 3 3 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)]
  decide +kernel

end MathlibExtTest.Combinatorics.Enumerative.Partition.DiagonalSequencesCardDiagonalClassFilterCardPartsEqOfLt
