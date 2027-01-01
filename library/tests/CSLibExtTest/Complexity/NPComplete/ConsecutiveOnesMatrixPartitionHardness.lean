/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ConsecutiveOnesMatrixPartitionHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction to CONSECUTIVE ONES MATRIX PARTITION
-/

namespace CSLibExtTest.Complexity.NPComplete.ConsecutiveOnesMatrixPartition

open MetaMathlibExt.Complexity.NPComplete.ConsecutiveOnesMatrixPartition
open MetaMathlibExt.BitstringEncoding Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

-- The three edges of a triangle need separate orders. The last row uses a swap.
example : consecutiveOnesMatrixPartitionDec (bitEncode
    ((3, [[true, true, false], [false, true, true], [true, false, true]]) :
      ConsecutiveOnesMatrixPartitionInstance)) = true := by
  rw [consecutiveOnesMatrixPartitionDec, bitDecode_bitEncode]
  simp only [decide_eq_true_eq]
  refine ⟨by simp [WellFormed], fun r => decide (r.val < 2), ⟨Equiv.refl _, ?_⟩,
    ⟨Equiv.swap 0 1, ?_⟩⟩ <;> decide

-- Neither a malformed matrix nor a decoding failure may pass as an empty partition.
example : consecutiveOnesMatrixPartitionDec
    (bitEncode ((2, [[true]]) : ConsecutiveOnesMatrixPartitionInstance)) = false := by
  simp [consecutiveOnesMatrixPartitionDec, WellFormed]

example : consecutiveOnesMatrixPartitionDec [] = false := rfl

-- The same polynomial-time map accepts the empty conjunction and rejects both the empty
-- clause and a bit string that does not decode as a formula.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    consecutiveOnesMatrixPartitionDec (f (encodeCNF [])) = true ∧
    consecutiveOnesMatrixPartitionDec (f (encodeCNF [[]])) = false ∧
    consecutiveOnesMatrixPartitionDec (f []) = false := by
  obtain ⟨f, ht, h⟩ := satDec_polyManyOneRed_consecutiveOnesMatrixPartition
  refine ⟨f, ht, ?_⟩
  rw [← h, ← h, ← h, satDec_encodeCNF, Bool.eq_false_iff, Ne, satDec_encodeCNF]
  refine ⟨⟨fun _ => false, by simp⟩, ?_, satDec_of_decodeCNF_eq_none rfl⟩
  rintro ⟨v, hv⟩
  simpa using hv [] (by simp)

end CSLibExtTest.Complexity.NPComplete.ConsecutiveOnesMatrixPartition
