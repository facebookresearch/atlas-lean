/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.O3UnitChainsNoWaitTotalTardinessMemNP

/-!
# Tests for the no-wait open-shop verifier

Exercise the decoded verifier, including its successor and suffix-sum checks.
-/

namespace CSLibExtTest.Complexity.NPComplete.O3UnitChainsNoWaitTotalTardinessMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.O3UnitChainsNoWaitTotalTardiness
open MetaMathlibExt.Complexity.NPComplete.F3UnitChainsLateJobs (F3UnitChainsLateJobsInstance)

example : o3UnitChainsNoWaitTotalTardinessDec ∈ Cslib.Complexity.NP :=
  o3UnitChainsNoWaitTotalTardiness_mem_NP

-- No jobs require only the initial index and no rows. Truncating the instance fails.
example : verify (([], [], 0), certificate 0 []) = true := by decide +kernel
example : (bitDecode (α := F3UnitChainsLateJobsInstance) [true]).any
    (fun i => verify (i, certificate 0 [])) = false := by decide +kernel

-- The one-bit payload [false] decodes to 2, a noncanonical budget for a single late job.
example : (bitDecode (α := F3UnitChainsLateJobsInstance)
    (delimit (bitEncode ([1] : List ℕ)) ++ (delimit [] ++ [false]))).any
    (fun i => verify (i, certificate 1 [[0, 1, 0, 2, 3, 2, 3, 2]])) = true := by decide +kernel

-- Jobs with due dates 2 and 4 run back to back in chain order. Their tardinesses are 1 and 2.
private def chain (a : List (ℕ × ℕ)) (k : ℕ) : F3UnitChainsLateJobsInstance :=
  ([2, 4], a, k)

private def rows (total : ℕ) :=
  [[0, 1, 2, 0, 3, 1, 3, total], [3, 5, 3, 4, 6, 2, 6, 2]]

example : verify (chain [(0, 1)] 3, certificate 2 (rows 3)) = true := by decide +kernel

-- Understating the first suffix sum does not let the schedule meet a lower budget.
example : verify (chain [(0, 1)] 2, certificate 2 (rows 2)) = false := by decide +kernel
example : verify (chain [(0, 1)] 2, certificate 2 (rows 3)) = false := by decide +kernel

-- Omitting the last successor, duplicating an arc, or reversing it all fail.
example : verify (chain [(0, 1)] 3, certificate 1 (rows 3)) = false := by decide +kernel
example : verify (chain [(0, 1), (0, 1)] 3, certificate 2 (rows 3)) = false := by decide +kernel
example : verify (chain [(1, 0)] 3, certificate 2 (rows 3)) = false := by decide +kernel

end CSLibExtTest.Complexity.NPComplete.O3UnitChainsNoWaitTotalTardinessMemNP
