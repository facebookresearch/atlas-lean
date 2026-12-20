/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ThreeDedicatedProcessorSchedulingHardness
import CSLibExt.Computability.Complexity.Karp.PartitionComplete

namespace MetaMathlibExt.Complexity.NPComplete.ThreeDedicatedProcessorScheduling

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.Partition

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
    threeDedicatedProcessorSchedulingDec :=
  satDec_polyManyOneRed_threeDedicatedProcessorScheduling

-- A malformed frame differs from a list of zeroes, although neither gives any positive jobs.
example : convertBits (reduceToSubsetSum [true]) = [] := by decide

example : convertBits (reduceToSubsetSum (bitEncode ([0, 0] : List ℕ))) =
    bitEncode (([], 1) : ThreeDedicatedProcessorSchedulingInstance) := by decide

-- The two occurrences survive separately; the zero does not become a job.
example : convertBits (reduceToSubsetSum (bitEncode ([1, 0, 1] : List ℕ))) =
    bitEncode (([(2, [0, 1]), (2, [0, 2]), (2, [1, 2]), (4, [1]), (4, [2]),
      (2, [0]), (2, [0])], 8) : ThreeDedicatedProcessorSchedulingInstance) := by
  change gadgetBits (Computability.encodeNat 2)
    ([2, 0, 2].flatMap fun n => delimit (Computability.encodeNat n)) = _
  rw [gadgetBits_encode (by decide)]
  rfl

-- Two equal jobs fit. A single job of their combined length cannot straddle the gap.
example : ThreeDedicatedProcessorSchedulingFeasible (gadget 2 [2, 2]) := by
  rw [gadget_iff (by decide) _ (by decide)]
  exact ⟨[2], List.sublist_cons_of_sublist _ (List.Sublist.refl _), rfl⟩

example : ¬ ThreeDedicatedProcessorSchedulingFeasible (gadget 2 [4]) := by
  rw [gadget_iff (by decide) _ (by decide)]
  rintro ⟨ys, hy, h⟩
  rcases List.sublist_cons_iff.mp hy with hy | ⟨zs, rfl, hz⟩
  · simp at hy
    simp [hy] at h
  · simp at hz
    simp [hz] at h

end MetaMathlibExt.Complexity.NPComplete.ThreeDedicatedProcessorScheduling
