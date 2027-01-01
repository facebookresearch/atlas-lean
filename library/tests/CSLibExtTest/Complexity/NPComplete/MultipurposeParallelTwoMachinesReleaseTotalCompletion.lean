/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesReleaseTotalCompletion
import CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesReleaseTotalCompletionMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.SATComplete

/-! # Tests for the reduction to two-machine scheduling with release dates -/

namespace CSLibExtTest.Complexity.NPComplete.MultipurposeParallelTwoMachinesReleaseTotalCompletion

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesReleaseTotalCompletion
open Cslib.Complexity

example : NPComplete multipurposeParallelTwoMachinesReleaseTotalCompletionDec :=
  NPComplete.mk multipurposeParallelTwoMachinesReleaseTotalCompletion_mem_NP
    (NPHard.of_polyManyOneRed MetaMathlibExt.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_multipurposeParallelTwoMachinesReleaseTotalCompletion)

-- No items: just the two final jobs, released at zero.
example : gadget [] = ((2, [[(1, [1, 2])], [(1, [1, 2])]], 2), [0, 0]) := rfl

-- Two equal weights give a gap of three, a wait budget of two and a final release at eight.
example : gadget [1, 1] =
    ((2, [[(3, [1, 2])], [(3, [1, 2])], [(5, [1, 2])], [(3, [1, 2])],
      [(5, [1, 2])], [(3, [1, 2])]], 46), [8, 8, 3, 3, 0, 0]) := rfl

-- Repeated weights are separate occurrences, and an item of weight zero is allowed.
example : multipurposeParallelTwoMachinesReleaseTotalCompletionDec
    (reduce (bitEncode ([2, 0, 2] : List ℕ))) = true := by
  rw [← correct, MetaMathlibExt.Complexity.NPComplete.Partition.partitionDec_bitEncode]
  exact ⟨[2], by simp, rfl⟩

-- A single unit weight leaves one machine busy at the final release.
example : multipurposeParallelTwoMachinesReleaseTotalCompletionDec
    (reduce (bitEncode ([1] : List ℕ))) = false := by
  rw [← correct, Bool.eq_false_iff, ne_eq,
    MetaMathlibExt.Complexity.NPComplete.Partition.partitionDec_bitEncode]
  rintro ⟨l, _, h⟩
  simp only [List.sum_cons, List.sum_nil] at h
  omega

-- The noncanonical payload `[false]` decodes to two. A truncated frame gives a malformed shop.
example : reduce [true, false, false] = bitEncode (gadget [2]) := rfl
example : reduce [true] = bitEncode
    (((0, [], 0), []) : MultipurposeParallelTwoMachinesReleaseTotalCompletionInstance) := rfl

end CSLibExtTest.Complexity.NPComplete.MultipurposeParallelTwoMachinesReleaseTotalCompletion
