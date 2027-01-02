/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MultiprocessorTaskJobShopThreeJobsTotalCompletionMemNP

/-!
# Tests for the verifier of JMPT3|n=3|ΣC_i

Job zero needs machines 1 and 2 for two time units and then machine 3 for one; job one needs
machine 2 for one unit and then machines 1 and 3 for two; job two is a zero-length task on
machine 1. Starting job one when job zero's first task completes gives the completion times 3, 5
and 0, so the bound 8 is tight. A certificate is the list of completion bounds of the three jobs
together with the rows `(j, k, s)` of start times.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskJobShopThreeJobsTotalCompletion

open MultiPurposeJobShopThreeJobs (MPMJobShopInstance)
open MetaMathlibExt.BitstringEncoding (bitDecode delimit)

private def shop : MPMJobShopInstance :=
  (3, [[(2, [1, 2]), (1, [3])], [(1, [2]), (2, [1, 3])], [(0, [1])]], 8)

private def accepts (bounds : List ℕ) (rows : List (ℕ × ℕ × ℕ)) :=
  check (shop, bounds, rows)

-- The tight schedule, with the zero-length task inside job zero's first task.
example : accepts [3, 5, 0] [(0, 0, 0), (0, 1, 2), (1, 0, 2), (1, 1, 3), (2, 0, 0)] = true := by
  decide +kernel

-- Completion bounds summing to more than `K = 8` are rejected.
example : accepts [3, 5, 1] [(0, 0, 0), (0, 1, 2), (1, 0, 2), (1, 1, 3), (2, 0, 0)] = false := by
  decide +kernel

-- A final task that completes after its job's bound is rejected.
example : accepts [2, 5, 1] [(0, 0, 0), (0, 1, 2), (1, 0, 2), (1, 1, 3), (2, 0, 0)] = false := by
  decide +kernel

-- Dropping the row of job one's second task leaves that task uncovered.
example : accepts [3, 5, 0] [(0, 0, 0), (0, 1, 2), (1, 0, 2), (2, 0, 0)] = false := by
  decide +kernel

-- Job one cannot start at time 1: job zero's first task still occupies machine 2.
example : accepts [3, 5, 0] [(0, 0, 0), (0, 1, 2), (1, 0, 1), (1, 1, 3), (2, 0, 0)] = false := by
  decide +kernel

-- Job zero's second task cannot start before its first task completes.
example : accepts [3, 5, 0] [(0, 0, 0), (0, 1, 1), (1, 0, 2), (1, 1, 3), (2, 0, 0)] = false := by
  decide +kernel

-- The shared verifier rejects a malformed instance before running the decoded check.
example : (bitDecode (delimit [true] ++ [])).elim false check = false := by decide

example : multiprocessorTaskJobShopThreeJobsTotalCompletionDec ∈ Cslib.Complexity.NP :=
  multiprocessorTaskJobShopThreeJobsTotalCompletion_mem_NP

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskJobShopThreeJobsTotalCompletion
