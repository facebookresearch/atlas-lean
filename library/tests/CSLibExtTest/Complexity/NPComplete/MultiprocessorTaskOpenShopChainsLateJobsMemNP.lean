/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsLateJobsMemNP

/-! # Boundary checks for unit-time open-shop certificates -/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsLateJobs

example : multiprocessorTaskOpenShopChainsLateJobsDec ∈ Cslib.Complexity.NP :=
  multiprocessorTaskOpenShopChainsLateJobs_mem_NP

-- The first job finishes exactly on its due date. The second has to run later.
private def chained : Inst := (2, [[0, 1]], [([1], 1), ([1], 1)], [(0, 1)], 1)

set_option synthInstance.maxSize 1024 in
example : check (chained, indices 2, [[0], [1]], [1]) := by
  simp only [check, indexCheck, Closed, Covers, stageCheck, jobCheck, arcCheck, uniqueKeys,
    operationCheck, over, pairCheck]
  decide

-- Neither omitting a late job nor listing it twice passes this budget.
example : ¬ check (chained, indices 2, [[0], [1]], []) := by
  intro h
  have ho := h.2.2.2.2.2.1 (1, [0]) (by decide) (by decide) (0, []) (by decide) (by decide)
  exact List.not_mem_nil (ho.1 (by decide))

example : ¬ check (chained, indices 2, [[0], [1]], [1, 1]) :=
  fun h => h.2.2.2.2.2.2 (by decide)

-- Swapping the slots satisfies the machine restriction but violates the chain.
example : ¬ pairCheck chained (indices 2, [[1], [0]], [0]) 0 0 1 0 := by
  unfold pairCheck
  decide

-- Distinct stages still conflict when they share a machine.
example : ¬ pairCheck (2, [[0, 1], [1]], [([1, 1], 2), ([1, 1], 2)], [], 0)
    (indices 2, [[0, 1], [1, 0]], []) 0 0 1 1 := by
  unfold pairCheck
  decide

-- Omitting the middle index cannot hide a violation in job 1.
example : ¬ Closed [(0, []), (2, [0, 0])] := by
  unfold Closed
  decide

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsLateJobs
