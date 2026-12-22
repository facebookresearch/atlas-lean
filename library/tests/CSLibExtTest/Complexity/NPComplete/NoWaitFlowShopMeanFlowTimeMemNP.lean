/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.NoWaitFlowShopMeanFlowTimeMemNP

namespace MetaMathlibExt.Complexity.NPComplete.NoWaitFlowShopMeanFlowTime

example : noWaitFlowShopMeanFlowTimeDec ∈ Cslib.Complexity.NP :=
  noWaitFlowShopMeanFlowTime_mem_NP

-- With no jobs the processor count need not be written out in the certificate.
example : Valid ((2 ^ 40, [], 1), []) := by
  simp only [Valid, Across, Steps, Local, Separate]
  decide

-- Two jobs finishing at 2 and 3, with a tight sum bound.
example : Valid ((2, [[1, 1], [1, 1]], 5),
    [(2, 5, 2, [(0, 1), (1, 2)]), (1, 3, 3, [(1, 2), (2, 3)])]) := by
  simp only [Valid, Across, Steps, Local, Separate]
  decide

-- A gap breaks no-wait, even with the right durations and completion time.
example : ¬ Valid ((2, [[1, 1]], 3), [(1, 3, 3, [(0, 1), (2, 3)])]) := by
  simp only [Valid, Across, Steps, Local, Separate]
  decide

-- Zero-length tasks on one processor still need different start times.
example : ¬ Valid ((1, [[0], [0]], 1), [(2, 0, 0, [(0, 0)]), (1, 0, 0, [(0, 0)])]) := by
  simp only [Valid, Across, Steps, Local, Separate]
  decide

-- A forged suffix sum cannot make two unit jobs fit under 2.
example : ¬ Valid ((1, [[1], [1]], 2), [(2, 2, 1, [(0, 1)]), (1, 2, 2, [(1, 2)])]) := by
  simp only [Valid, Across, Steps, Local, Separate]
  decide

end MetaMathlibExt.Complexity.NPComplete.NoWaitFlowShopMeanFlowTime
