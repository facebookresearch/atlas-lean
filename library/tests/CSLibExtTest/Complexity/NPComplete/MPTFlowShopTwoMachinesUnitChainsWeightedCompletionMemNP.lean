/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MPTFlowShopTwoMachinesUnitChainsWeightedCompletionMemNP

/-! # Tests of the MPT flow-shop certificate conditions -/

namespace CSLibExtTest.Complexity.NPComplete.MPTFlowShopTwoMachinesUnitChainsWeightedCompletion

open MetaMathlibExt.Complexity.NPComplete.MPTFlowShopTwoMachinesUnitChainsWeightedCompletion

example : mptFlowShopTwoMachinesUnitChainsWeightedCompletionDec ∈ Cslib.Complexity.NP :=
  mptFlowShopTwoMachinesUnitChainsWeightedCompletion_mem_NP

-- An empty machine set allows both jobs to run in the same slot.
example : Accept ([[]], [3, 5], [], 8) ([0, 1, 2], [[0], [0]], [1, 1], [0, 3, 8]) := by
  simp [Accept, Covers, Machines, Included, Arcs, Slots, Costs, Sweep, start, finish, paid,
    List.getD]

-- Even an empty shop needs a stage; no weight or cost entry is required.
example : Accept ([[1]], [], [], 0) ([0, 1], [], [], []) := by
  simp [Accept, Covers, Machines, Included, Arcs, Slots, Costs, Sweep]

-- A zero-weight job still cannot precede itself.
example : ¬ Accept ([[0]], [0], [(0, 0)], 0) ([0, 1], [[0]], [1], [0, 0]) := by
  intro h
  have le := h.2.2.2.2.2.2.1 (0, 0) (by decide) 0 (by decide) (by decide)
  exact absurd le (by decide)

-- Sharing even one machine rules out simultaneous starts across different stages.
example : ¬ Slots ([[0], [0, 1]], [1, 1], [], 5)
    ([0, 1, 2], [[0, 1], [1, 2]], [2, 3], [0, 2, 5]) := by
  unfold Slots Sweep
  decide

-- The chain is respected, but the cumulative cost is one short.
example : ¬ Costs ([[1]], [3, 5], [(0, 1)], 13)
    ([0, 1, 2], [[0], [1]], [1, 2], [0, 3, 12]) := by
  unfold Costs Sweep
  decide

-- Repeated arcs cannot hide behind equal endpoints, nor can a witness skip an index.
example : ¬ Arcs [0, 1, 2] 2 [(0, 1), (0, 1)] := by unfold Arcs Sweep; decide
example : ¬ Covers [0, 2] 2 := by unfold Covers; decide

end CSLibExtTest.Complexity.NPComplete.MPTFlowShopTwoMachinesUnitChainsWeightedCompletion
