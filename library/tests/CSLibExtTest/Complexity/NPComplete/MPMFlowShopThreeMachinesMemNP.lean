/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MPMFlowShopThreeMachinesMemNP

namespace MetaMathlibExt.Complexity.NPComplete.MPMFlowShopThreeMachines

example : mpmFlowShopThreeMachinesDec ∈ Cslib.Complexity.NP := mpmFlowShopThreeMachines_mem_NP

-- Jobs run concurrently on different machines, finishing exactly at the bound.
example : accepts (((1, [[2], [2]], 2), [[0, 1]]),
    ([0, 1, 2], [[0, 0]], [[2, 2]], [[0, 1]])) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [indices]
  · unfold shape FlowShopScheduling.WellFormed
    decide
  · unfold operations cell
    decide

-- A zero-duration last operation can start at the deadline, on a machine numbered above it.
example : operations ((2, [[1, 0]], 1), [[0], [2]])
    ([0, 1, 2], [[0], [1]], [[1], [1]], [[0], [2]]) := by
  unfold operations cell
  decide

-- Both counts are present, but the missing predecessor 2 would hide the third job.
example : ¬indices ((1, [[2], [2], [2]], 2), [[0, 1]]) [0, 1, 3] := by
  simp [indices]

-- Job 0 at stage 1 clashes with job 1 at stage 0 on machine 0.
example : ¬operations ((2, [[1, 1], [1, 1]], 3), [[0], [0, 1]])
    ([0, 1, 2], [[0, 1], [1, 2]], [[1, 2], [2, 3]], [[0, 0], [0, 1]]) := by
  unfold operations cell
  decide

-- Equal machine sets in different orders are invalid even when there are no jobs.
example : ¬shape ((2, [], 1), [[0, 1], [1, 0, 0]]) [0, 1, 2] := by
  unfold shape FlowShopScheduling.WellFormed
  decide

end MetaMathlibExt.Complexity.NPComplete.MPMFlowShopThreeMachines
