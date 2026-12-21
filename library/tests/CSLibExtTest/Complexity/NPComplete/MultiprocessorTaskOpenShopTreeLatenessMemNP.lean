/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTreeLatenessMemNP

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTreeLateness

example : multiprocessorTaskOpenShopTreeLatenessDec ∈ Cslib.Complexity.NP :=
  multiprocessorTaskOpenShopTreeLateness_mem_NP

-- With due date -1 and bound 2, a single job may finish at 1. The default start
-- time zero in the empty table is just as valid as an explicit zero.
example : Pass (1, [[0]], [([1], 0, 1)], [], 2, 0) ([0, 1, 2], [], []) := by
  simp [Pass, Covers, Shape, Separate, InTime, Closed, Tree, CoverArc, Same, Each, Arc,
    Reaches, cell, List.getD]

-- A redundant arc from 0 to 2 does not give 0 a second immediate successor.
private def chain : Input :=
  (1, [[0]], [([1], 2, 0), ([1], 3, 0), ([1], 4, 0)], [(0, 1), (1, 2), (0, 2)], 0, 1)

private def closureTable : Table := [[0, 1, 1], [0, 0, 1], [0, 0, 0]]

example : Tree chain [0, 1, 2] closureTable := by
  unfold Tree CoverArc Each Reaches cell closureTable chain
  decide

-- A false reachability claim in the opposite direction fails the recurrence.
example : ¬ Closed chain [0, 1, 2] [[0, 1, 1], [0, 0, 1], [1, 0, 0]] := by
  unfold Closed Each Reaches cell Arc chain
  decide

-- The negative lateness bound moves every deadline back by one slot.
example : InTime chain [0, 1, 2, 3, 4] [[0], [1], [2]] := by
  unfold InTime Each cell chain
  decide

example : ¬ InTime chain [0, 1, 2, 3, 4] [[0], [1], [3]] := by
  unfold InTime Each cell chain
  decide

-- Omitting an index cannot hide a check on the middle job.
example : ¬ Covers [0, 2, 3] chain.2.2.1 := by
  unfold Covers chain
  decide

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTreeLateness
