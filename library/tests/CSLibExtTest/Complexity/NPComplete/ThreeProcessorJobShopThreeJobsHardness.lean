/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ThreeProcessorJobShopThreeJobsHardness
import CSLibExt.Complexity.NPComplete.ThreeProcessorJobShopThreeJobsMemNP
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# Tests for the reduction to three-processor job-shop scheduling with three jobs

Covers the instance built from a PARTITION instance (its shape, and an explicit schedule for the
empty list), the reduction on a yes-instance, an odd total, an even total that cannot be split
and a malformed bit string, and NP-completeness together with membership in NP.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorJobShopThreeJobs

open JobShopScheduling BitstringEncoding Cslib.Complexity

example : PolyManyOneRed Cslib.CookLevin.satDec threeProcessorJobShopThreeJobsDec :=
  satDec_polyManyOneRed_threeProcessorJobShopThreeJobs

-- With membership in NP, the reduction gives NP-completeness.
example : NPComplete threeProcessorJobShopThreeJobsDec :=
  NPComplete.mk threeProcessorJobShopThreeJobs_mem_NP
    (NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_threeProcessorJobShopThreeJobs)

-- The weight `1` is doubled, `b = 2` and the deadline is `11 * 2 * 1 + 4 * 2 - 1`.
example : fromPartition [1] = (3, [[(4, 3), (6, 1), (4, 3)],
    [(2, 3), (4, 1), (4, 3), (2, 1), (12, 3), (4, 1)],
    [(14, 2), (2, 1), (4, 2), (2, 1), (6, 2)]], 29) := rfl

-- The empty list gives a well-formed instance with deadline `3`, met by an explicit schedule.
example : fromPartition [] = (3, [[(2, 3)], [(1, 3), (2, 1)], [(3, 2)]], 3) := rfl

example : RestrictedWellFormed (fromPartition []) := shop_wellFormed Nat.one_pos []

example : JobShopSchedulingFeasible (3, [[(2, 3)], [(1, 3), (2, 1)], [(3, 2)]], 3) :=
  ⟨fun t => ([[1], [0, 1], [0]].getD t.1 []).getD t.2 0, by decide, by decide, by decide,
    by decide⟩

-- `[1, 1]` splits into two halves of sum `1`.
example : threeProcessorJobShopThreeJobsDec (reduce (bitEncode [1, 1])) = true := by
  rw [← reduce_correct, Partition.partitionDec_bitEncode]
  exact ⟨[1], (List.Sublist.refl _).cons 1, rfl⟩

-- An odd total cannot be split.
example : threeProcessorJobShopThreeJobsDec (reduce (bitEncode [1, 2])) = false := by
  rw [← reduce_correct, Bool.eq_false_iff, ne_eq, Partition.partitionDec_bitEncode]
  rintro ⟨s, -, h⟩
  change s.sum * 2 = 3 at h
  omega

-- Nor can the even total of `[2, 4]`: no sublist sums to `3`.
example : threeProcessorJobShopThreeJobsDec (reduce (bitEncode [2, 4])) = false := by
  rw [← reduce_correct, Bool.eq_false_iff, ne_eq, Partition.partitionDec_bitEncode]
  rintro ⟨s, hs, h⟩
  have : ∀ s ∈ [2, 4].sublists, s.sum * 2 ≠ [2, 4].sum := by decide
  exact this s (List.mem_sublists.mpr hs) h

-- A bit string that is not a list of numbers is sent to a malformed instance.
example : reduce [true] = bitEncode ((0, [], 0) : JobShopSchedulingInstance) := rfl

example : threeProcessorJobShopThreeJobsDec (reduce [true]) = false := by
  rw [← reduce_correct]
  rfl

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorJobShopThreeJobs
