/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopMakespanMemNP

/-!
# Tests of the MPT open-shop verifier

Small certificates exercise the index checks, stage sets and both sources of conflict.
-/

namespace CSLibExtTest.Complexity.NPComplete.MultiprocessorTaskOpenShopMakespanMemNP

open MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopMakespan
open MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopThreeJobs
  (MultipurposeFlowShopThreeJobsInstance)

private def run (i : MultipurposeFlowShopThreeJobsInstance) (t : List (List (ℕ × ℕ))) :=
  check i ([0, 1, 2], t)

-- Tasks on the same processor can meet at an endpoint, but cannot overlap.
example : run (1, [[0]], [[1], [1]], 2) [[(0, 1)], [(1, 2)]] = true := by decide +kernel
example : run (1, [[0]], [[1], [1]], 2) [[(0, 1)], [(0, 1)]] = false := by decide +kernel

-- Different stages of different jobs can overlap only if their processor sets are disjoint.
example : run (2, [[0], [1]], [[1, 0], [0, 1]], 1)
    [[(0, 1), (0, 0)], [(0, 0), (0, 1)]] = true := by decide +kernel
example : run (2, [[0], [1, 0]], [[1, 0], [0, 1]], 1)
    [[(0, 1), (0, 0)], [(0, 0), (0, 1)]] = false := by decide +kernel

-- An empty processor set permits parallel jobs but not simultaneous tasks of one job.
example : run (1, [[]], [[1], [1]], 1) [[(0, 1)], [(0, 1)]] = true := by decide +kernel
example : run (1, [[], [0]], [[1, 1]], 1) [[(0, 1), (0, 1)]] = false := by decide +kernel

-- A zero-duration task strictly inside another task occupies no time.
example : run (1, [[], [0]], [[2, 0]], 2) [[(0, 2), (1, 1)]] = true := by decide +kernel

-- A forged finish or a finish beyond the deadline cannot pass.
example : run (1, [[0]], [[2]], 1) [[(0, 1)]] = false := by decide +kernel
example : run (1, [[0]], [[2]], 1) [[(0, 2)]] = false := by decide +kernel

-- Stage equality is set equality, even when there are no jobs.
example : run (1, [[0], [0, 0]], [], 0) [] = false := by decide +kernel
example : run (1, [[0], []], [], 0) [] = true := by decide +kernel

-- A list containing the dimension but omitting its predecessor cannot hide a conflict.
example : check (1, [[0]], [[1], [1]], 1) ([1, 2], [[(0, 1)], [(0, 1)]]) = false := by
  decide +kernel

example : multiprocessorTaskOpenShopMakespanDec [true] = false := by rfl

example : multiprocessorTaskOpenShopMakespanDec ∈ Cslib.Complexity.NP :=
  multiprocessorTaskOpenShopMakespan_mem_NP

end CSLibExtTest.Complexity.NPComplete.MultiprocessorTaskOpenShopMakespanMemNP
