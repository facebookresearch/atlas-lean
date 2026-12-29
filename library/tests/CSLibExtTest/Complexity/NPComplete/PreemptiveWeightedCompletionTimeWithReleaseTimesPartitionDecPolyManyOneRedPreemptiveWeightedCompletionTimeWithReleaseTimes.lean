/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PreemptiveWeightedCompletionTimeWithReleaseTimesPartitionDecPolyManyOneRedPreemptiveWeightedCompletionTimeWithReleaseTimes

/-!
# Tests for the PARTITION scheduling reduction

One polynomial-time map preserves positive, negative, zero-containing, and malformed inputs.
-/

namespace CSLibExtTest.Complexity.NPComplete.PreemptiveWeightedCompletionTimeWithReleaseTimesPartitionDecPolyManyOneRedPreemptiveWeightedCompletionTimeWithReleaseTimes

open MetaMathlibExt BitstringEncoding ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete
open PreemptiveWeightedCompletionTimeWithReleaseTimes

private theorem yes_partition : Partition.PartitionFeasible [1, 2, 3] :=
  ⟨[1, 2], by decide, by decide⟩

private theorem no_partition : ¬ Partition.PartitionFeasible [1, 2, 5] := by
  rintro ⟨s, hs, he⟩
  have h : ∀ s ∈ ([1, 2, 5] : List ℕ).sublists, s.sum * 2 ≠ 8 := by decide
  exact h s (List.mem_sublists.mpr hs) (by simpa using he)

-- One reduction simultaneously preserves yes, no, zero-containing, and malformed inputs.
example : ∃ r : List Bool → List Bool, IsPolyTime r ∧
    preemptiveWeightedCompletionTimeWithReleaseTimesDec (r (bitEncode ([1, 2, 3] : List ℕ))) =
      true ∧
    preemptiveWeightedCompletionTimeWithReleaseTimesDec (r (bitEncode ([1, 2, 5] : List ℕ))) =
      false ∧
    preemptiveWeightedCompletionTimeWithReleaseTimesDec
      (r (bitEncode ([0, 1, 2, 3, 0] : List ℕ))) = true ∧
    preemptiveWeightedCompletionTimeWithReleaseTimesDec (r [true]) = false := by
  obtain ⟨r, hr, he⟩ :=
    partitionDec_polyManyOneRed_preemptiveWeightedCompletionTimeWithReleaseTimes
  refine ⟨r, hr, ?_, ?_, ?_, ?_⟩
  · rw [← he]
    exact Partition.partitionDec_bitEncode _ |>.mpr yes_partition
  · rw [← he, Bool.eq_false_iff]
    exact fun h => no_partition ((Partition.partitionDec_bitEncode _).mp h)
  · rw [← he]
    apply (Partition.partitionDec_bitEncode _).mpr
    exact ⟨[1, 2], by decide, by decide⟩
  · rw [← he]
    rfl

end CSLibExtTest.Complexity.NPComplete.PreemptiveWeightedCompletionTimeWithReleaseTimesPartitionDecPolyManyOneRedPreemptiveWeightedCompletionTimeWithReleaseTimes
