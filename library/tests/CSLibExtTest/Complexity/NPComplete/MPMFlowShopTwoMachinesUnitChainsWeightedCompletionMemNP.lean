/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsWeightedCompletionMemNP

/-!
# Tests of the flow-shop certificate
-/

namespace MetaMathlibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsWeightedCompletion

example : mpmFlowShopTwoMachinesUnitChainsWeightedCompletionDec ∈ Cslib.Complexity.NP :=
  mpmFlowShopTwoMachinesUnitChainsWeightedCompletion_mem_NP

-- A zero-weight predecessor still delays its successor. Both use machine 1 at the second stage.
private def chain : Shop := ([[0], [1, 0]], [0, 3], [(0, 1)], 12)
private def plan : Ticket := ([0, 1], [[0, 1], [2, 3]], [[0, 1], [0, 1]], [2, 4], [0, 0, 12])

example : Pass (chain, plan) := by
  simp [Pass, Shape, Unique, Arcs, Budget, Slots, Loop, Covers, cell, chain, plan,
    Fin.forall_fin_succ]
  decide

-- A false running cost cannot turn a tight schedule into a cheaper one.
example : ¬ Budget chain ([0, 1], [], [], [2, 4], [0, 0, 11]) := by
  unfold Budget Loop Covers
  decide

-- Leaving a job out of the index list does not skip the corresponding check.
example : ¬ Budget chain ([0], [], [], [2, 4], [0, 0, 12]) := by
  unfold Budget Loop Covers
  decide

-- A shared machine cannot serve two simultaneous operations, even at different stages.
example : ¬ Slots chain ([0, 1], [[0, 1], [1, 2]], [[0, 0], [0, 1]], [2, 3], []) := by
  simp [Slots, Loop, Covers, cell, chain, Fin.forall_fin_succ]

-- Machine sets are compared extensionally, even when there are no jobs.
example : ¬ Shape ([[1, 0], [0, 1, 1]], [], [], 0) plan := by
  unfold Shape Unique Covers
  decide

example : Pass (([[1]], [], [], 0), ([0], [], [], [], [])) := by
  simp [Pass, Shape, Unique, Arcs, Budget, Slots, Loop, Covers, cell]

end MetaMathlibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsWeightedCompletion
