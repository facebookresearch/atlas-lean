/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SequencingWithDeadlinesAndSetUpTimesHardness
import CSLibExt.Computability.Complexity.Karp.PartitionReductions

/-! Tests of the SAT reduction and of the scheduling instances emitted from PARTITION. -/

namespace MetaMathlibExt.Complexity.NPComplete.SequencingWithDeadlinesAndSetUpTimes

open BitstringEncoding Cslib.Complexity.Karp

example : Cslib.Complexity.PolyManyOneRed
    Cslib.CookLevin.satDec sequencingWithDeadlinesAndSetUpTimesDec :=
  satDec_polyManyOneRed_sequencingWithDeadlinesAndSetUpTimes

-- Equal weights still have distinct compilers. A zero between them takes no compiler number.
example : emit (Partition.reduceToSubsetSum (bitEncode ([1, 0, 1] : List ℕ))) =
    bitEncode (([0, 2, 2], [(1, 1, 0), (11, 22, 0), (2, 11, 1), (2, 11, 2),
      (2, 26, 1), (2, 26, 2)]) : SequencingWithDeadlinesAndSetUpTimesInstance) := by
  rw [emit_eq]
  rfl

-- When the total is zero, only the initial job and separator remain.
example : emit (Partition.reduceToSubsetSum (bitEncode ([0] : List ℕ))) =
    bitEncode (([0], [(1, 1, 0), (1, 2, 0)]) : SequencingWithDeadlinesAndSetUpTimesInstance) := by
  rw [emit_eq]
  rfl

-- The canonical no-instance stays negative through the entire SUBSET-SUM to scheduling map.
example : sequencingWithDeadlinesAndSetUpTimesDec (reduction noSS) = false := by
  rw [← correct, subsetSumDec_noSS]

end MetaMathlibExt.Complexity.NPComplete.SequencingWithDeadlinesAndSetUpTimes
