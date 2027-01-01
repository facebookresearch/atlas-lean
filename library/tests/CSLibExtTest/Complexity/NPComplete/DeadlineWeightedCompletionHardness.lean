/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.DeadlineWeightedCompletionHardness

/-! # Tests for the deadline weighted-completion reduction -/

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.DeadlineWeightedCompletion

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec deadlineWeightedCompletionDec :=
  satDec_polyManyOneRed_deadlineWeightedCompletion

-- Equal entries are distinct jobs, and zero entries need not become jobs.
example : deadlineWeightedCompletionDec (reduce (bitEncode ([0, 3, 3] : List ℕ))) = true := by
  rw [← reduce_correct, Partition.partitionDec_bitEncode]
  exact ⟨[3], by decide, by decide⟩

example : deadlineWeightedCompletionDec (reduce (bitEncode ([1] : List ℕ))) = false := by
  rw [← reduce_correct, Bool.eq_false_iff, ne_eq, Partition.partitionDec_bitEncode]
  rintro ⟨s, _, hs⟩
  simp at hs

-- The empty partition is valid; an incomplete frame is not.
example : deadlineWeightedCompletionDec (reduce []) = true := by
  rw [← reduce_correct, show ([] : List Bool) = bitEncode ([] : List ℕ) from rfl,
    Partition.partitionDec_bitEncode]
  exact ⟨[], .slnil, rfl⟩

example : deadlineWeightedCompletionDec (reduce [true]) = false := by
  rw [← reduce_correct]
  rfl

-- The natural-number decoder accepts a false-ended payload, so the map must preserve it.
example : reduce (delimit [false] ++ delimit [false]) = reduce (bitEncode ([2, 2] : List ℕ)) := by
  have h : bitDecode (delimit [false] ++ delimit [false]) = some ([2, 2] : List ℕ) := rfl
  simp [reduce, Partition.reduceToSubsetSum, h]

#print axioms satDec_polyManyOneRed_deadlineWeightedCompletion
