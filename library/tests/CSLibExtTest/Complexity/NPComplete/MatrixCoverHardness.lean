/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.MatrixCoverHardness
import CSLibExt.Computability.Complexity.Karp.PartitionComplete

namespace MetaMathlibExt.Complexity.NPComplete.MatrixCover

open BitstringEncoding

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec matrixCoverDec :=
  satDec_polyManyOneRed_matrixCover

-- Zero weights and distinct occurrences of the same weight survive the two maps.
example : outer [3, 0, 3] = (3, [[9, 0, 9], [0, 0, 0], [9, 0, 9]], 0, 0) := rfl

example : matrixCoverDec (bitEncode (outer [3, 0, 3])) = true := by
  rw [← outer_correct, Partition.partitionDec_bitEncode]
  exact ⟨[3], by decide, rfl⟩

example : matrixCoverDec (bitEncode (outer [])) = true := by
  rw [← outer_correct, Partition.partitionDec_bitEncode]
  exact ⟨[], .slnil, rfl⟩

-- This singleton is the fallback when the SUBSET-SUM parser rejects its input.
example : matrixCoverDec (bitEncode (outer [1])) = false := by
  rw [← outer_correct, Bool.eq_false_iff, Ne, Partition.partitionDec_bitEncode]
  rintro ⟨s, _, h⟩
  simp only [List.sum_cons, List.sum_nil] at h
  omega

-- The shifted operand must stay empty for zero rather than gain high zero bits.
example : shiftBits (delimit (bitEncode (0 : ℕ)) ++ (delimit [false, false] ++ [true])) = [] :=
  rfl

example : shiftBits (delimit (bitEncode (5 : ℕ)) ++ (delimit [false, false] ++ [true])) =
    bitEncode (20 : ℕ) := rfl

end MetaMathlibExt.Complexity.NPComplete.MatrixCover
