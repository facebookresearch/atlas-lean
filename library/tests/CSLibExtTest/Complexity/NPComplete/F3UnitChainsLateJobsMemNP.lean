/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.F3UnitChainsLateJobsMemNP

/-!
# Tests for the three-machine unit-time flow shop verifier

The two jobs in the chain finish at times `3` and `6`. The first is on time at equality,
while the second, due at `5`, must use the late-job allowance.
-/

namespace CSLibExtTest.Complexity.NPComplete.F3UnitChainsLateJobsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.F3UnitChainsLateJobs

example : f3UnitChainsLateJobsDec ∈ Cslib.Complexity.NP := f3UnitChainsLateJobs_mem_NP

private abbrev chain (k : ℕ) : F3UnitChainsLateJobsInstance := ([3, 5], [(0, 1)], k)

private abbrev schedule : Certificate := ([0, 3], [1, 4], [2, 5], [5], [0], [1])

example : verify (bitEncode (chain 1), bitEncode schedule) = true := by
  apply (verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)).mpr
  unfold Pass Rows
  decide

example : verify (bitEncode (chain 0), bitEncode schedule) = false := by
  rw [← Bool.not_eq_true, verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  unfold Pass Rows
  decide

-- Starting the second job at time `2` would meet the deadline but violates precedence.
example : verify (bitEncode (chain 0),
    bitEncode (([0, 2], [1, 3], [2, 4], [], [0], [1]) : Certificate)) = false := by
  rw [← Bool.not_eq_true, verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  unfold Pass Rows
  decide

-- A repeated arc is invalid even if the schedule obeys it.
example : verify (bitEncode (([3, 5], [(0, 1), (0, 1)], 1) : F3UnitChainsLateJobsInstance),
    bitEncode (([0, 3], [1, 4], [2, 5], [5], [0, 0], [1, 1]) : Certificate)) = false := by
  rw [← Bool.not_eq_true, verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  unfold Pass Rows
  decide

-- Two encodings of the same start time still collide.
example : uniqueColumn (delimit [false] ++ delimit [false, true]) = false := by
  have h : bitDecode (α := List ℕ) (delimit [false] ++ delimit [false, true]) = some [2, 2] := rfl
  rw [← Bool.not_eq_true, uniqueColumn_iff h]
  decide

example : verify ([], bitEncode schedule) = false := by
  have h : bitDecode (α := F3UnitChainsLateJobsInstance) [] = none := rfl
  simp [verify, h]

end CSLibExtTest.Complexity.NPComplete.F3UnitChainsLateJobsMemNP
