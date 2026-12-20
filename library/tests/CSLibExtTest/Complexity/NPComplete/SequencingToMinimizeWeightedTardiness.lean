/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SequencingToMinimizeWeightedTardiness
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete

/-!
# Tests of the reduction to weighted tardiness
-/

namespace CSLibExtTest.Complexity.NPComplete.SequencingToMinimizeWeightedTardiness

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.Complexity.NPComplete
open SequencingToMinimizeWeightedTardiness Cslib.Complexity.Karp

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
    sequencingToMinimizeWeightedTardinessDec :=
  satDec_polyManyOneRed_sequencingToMinimizeWeightedTardiness

-- An empty target still needs a positive budget and a positive separator.
example : emitJobs (encodeSS [] 0) = bitEncode (([(8, 16, 8)], 4) : Instance) := by
  rw [emitJobs_eq]
  rfl

-- Equal items are distinct occurrences. At target two, L is 128 and the slack is 64.
example : emitJobs (encodeSS [2, 2] 2) =
    bitEncode (([(128, 256, 130), (2, 2, 1), (2, 2, 1)], 320) : Instance) := by
  rw [emitJobs_eq]
  rfl

-- Dropping all zero entries preserves the empty partition.
example : sequencingToMinimizeWeightedTardinessDec (scheduleMap (bitEncode [0, 0])) = true := by
  rw [← scheduleMap_correct, Partition.partitionDec_bitEncode]
  exact ⟨[], List.nil_sublist _, rfl⟩

-- A single unit cannot be split; the list [1] is also the image of malformed SUBSET-SUM input.
example : sequencingToMinimizeWeightedTardinessDec (scheduleMap (bitEncode [1])) = false := by
  rw [← scheduleMap_correct, Bool.eq_false_iff, ne_eq, Partition.partitionDec_bitEncode]
  rintro ⟨s, _, h⟩
  simp only [List.sum_cons, List.sum_nil] at h
  omega

end CSLibExtTest.Complexity.NPComplete.SequencingToMinimizeWeightedTardiness
