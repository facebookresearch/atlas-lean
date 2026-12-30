/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.QuotientCutHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.Karp.Partition

/-!
# SAT reduces to QUOTIENT CUT: tests

The map from PARTITION instances to QUOTIENT CUT instances on small lists, on lists of sum zero, on
a list of odd sum and on a bit string that does not decode to a list. NP-hardness follows from the
reduction.
-/

namespace CSLibExtTest.Complexity.NPComplete.QuotientCutHardness

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete QuotientCut
open Cslib.Complexity

-- Two hubs of weight `3` and one vertex of weight `2` for each of the two equal entries.
example : ofPartition [1, 1] =
    (4, [3, 3, 2, 2], [(0, 1, 1), (0, 2, 2), (0, 3, 2), (1, 2, 2), (1, 3, 2)], 1) := by
  decide

-- The cut `{0, 2}` has weight `5` on both sides and costs `5`.
example : quotientCutDec (bitEncode ((4, [3, 3, 2, 2],
    [(0, 1, 1), (0, 2, 2), (0, 3, 2), (1, 2, 2), (1, 3, 2)], 1) : QuotientCutInstance)) = true := by
  simp only [quotientCutDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨wellFormed_twoHubs 2 [2, 2], {0, 2}, by decide, by decide, by decide⟩

-- The empty list and zero entries have sum zero. Their two hubs still have positive weight.
example : ofPartition [] = (2, [1, 1], [(0, 1, 1)], 1) := by decide

example : quotientCutDec (fromPartition (bitEncode ([] : List ℕ))) = true := by
  rw [← fromPartition_correct, Partition.partitionDec_bitEncode]
  exact ⟨[], .slnil, rfl⟩

example : quotientCutDec (fromPartition (bitEncode ([0, 0] : List ℕ))) = true := by
  rw [← fromPartition_correct, Partition.partitionDec_bitEncode]
  exact ⟨[], List.nil_sublist _, rfl⟩

-- A list of odd sum gives a no-instance.
example : quotientCutDec (fromPartition (bitEncode ([1, 2] : List ℕ))) = false := by
  rw [← fromPartition_correct, Bool.eq_false_iff, ne_eq, Partition.partitionDec_bitEncode]
  rintro ⟨s, -, hs⟩
  simp only [List.sum_cons, List.sum_nil] at hs
  omega

-- A dangling continuation bit does not decode to a list.
example : quotientCutDec (fromPartition [true]) = false := by
  rw [← fromPartition_correct]
  rfl

-- SAT reduces to QUOTIENT CUT, so the problem is NP-hard.
example : NPHard quotientCutDec :=
  NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard satDec_polyManyOneRed_quotientCut

end CSLibExtTest.Complexity.NPComplete.QuotientCutHardness
