/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoProcessorUnitChainsLateJobsMemNP

/-!
# Tests for the two-processor late-job verifier

Exercise the actual bit-string check, including malformed inputs and certificates.
-/

namespace CSLibExtTest.Complexity.NPComplete.TwoProcessorUnitChainsLateJobsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.TardyTasksUnitChains (TardyTasksUnitChainsInstance)
open MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitChainsLateJobs

example : twoProcessorUnitChainsLateJobsDec ∈ Cslib.Complexity.NP :=
  twoProcessorUnitChainsLateJobs_mem_NP

private def accepts (i : TardyTasksUnitChainsInstance) (c : Certificate) : Bool :=
  verify (bitEncode i, bitEncode c)

-- The empty schedule has no last index to compare with the sentinel.
example : accepts ([], [], 0) (0, [], [], []) = true := by decide

-- Two jobs can share the first slot. The first is late even then.
example : accepts ([0, 1], [], 1) (2, [0, 1], [0], [0, 0]) = true := by decide
example : accepts ([0, 1], [], 1) (2, [0, 1], [1], [0, 0]) = false := by decide
example : accepts ([0, 1], [], 0) (2, [0, 1], [0], [0, 0]) = false := by decide

-- Repeating the second index must not hide the first job.
example : accepts ([0, 1], [], 0) (2, [1, 1], [], [0, 0]) = false := by decide

-- A third job cannot share the slot, even with no precedence constraints.
example : accepts ([2, 2, 2], [], 0) (3, [0, 1, 2], [], [0, 0, 0]) = false := by decide

-- The two edges out of job zero are both immediate: this is not a chain order.
example : accepts ([1, 2, 2], [(0, 1), (0, 2)], 0) (3, [0, 1, 2], [], [0, 1, 1]) = false := by
  decide

-- A noncanonical binary deadline for job one decodes to two.
private def raw : List Bool :=
  delimit (delimit [true] ++ delimit [false]) ++
    (delimit (bitEncode ([(0, 1)] : List (ℕ × ℕ))) ++ bitEncode (0 : ℕ))

example : verify (raw, bitEncode ((2, [0, 1], [], [0, 1]) : Certificate)) = true := by decide
example : verify (raw, bitEncode ((2, [0, 1], [], [0, 0]) : Certificate)) = false := by decide
example : verify (raw, []) = false := by decide
example : verify ([], bitEncode ((0, [], [], []) : Certificate)) = false := by decide

end CSLibExtTest.Complexity.NPComplete.TwoProcessorUnitChainsLateJobsMemNP
