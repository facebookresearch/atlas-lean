/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MultipurposeOpenShopPrecedenceMakespanMemNP

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopPrecedenceMakespan

example : multipurposeOpenShopPrecedenceMakespanDec ∈ Cslib.Complexity.NP :=
  multipurposeOpenShopPrecedenceMakespan_mem_NP

private def two : Shop := (2, [[0], [1]], [[1, 1], [1, 1]], [], 2)

-- The jobs can run in opposite stage orders. Omitting a trailing zero has no effect.
example : MultipurposeOpenShopPrecedenceMakespanFeasible two := by
  apply (sound (i := two) (w := plan two [[0, 1], [1]] [[0, 1], [0, 1]]) ?_).2
  simp [valid, dimensions, environment, orderOk, slots, plan, two, cell, List.range_succ]

-- Running both jobs in the same order at the same times overbooks each machine.
example : ¬ slots (two, plan two [[0, 1], [0, 1]] [[0, 1], [0, 1]]) := by
  simp [slots, plan, two, cell, List.range_succ]

-- Duplicating one stage index must not hide a missing stage from the checker.
example : ¬ dimensions (two, ((2, [0, 1]), (2, [1, 1]), [], [])) := by
  unfold dimensions two
  decide

-- Distinct lists need not give distinct machine sets, even in the absence of jobs.
example : ¬ environment ((2, [[0, 1], [1, 0, 1]], [], [], 0),
    ((0, []), (2, [0, 1]), [], [])) := by
  simp [environment]

-- The listed relation itself must be transitive, not just acyclic.
example : ¬ orderOk ((1, [[0]], [[1], [1], [1]], [(0, 1), (1, 2)], 3),
    ((3, [0, 1, 2]), (1, [0]), [], [])) := by
  simp [orderOk]

end MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopPrecedenceMakespan
