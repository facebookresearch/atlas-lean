/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MPTFlowShopTwoMachinesUnitChainsTotalTardinessMemNP

/-! # Checks for the MPT flow-shop tardiness certificate -/

namespace MetaMathlibExt.Complexity.NPComplete.MPTFlowShopTwoMachinesUnitChainsTotalTardiness

example : mptFlowShopTwoMachinesUnitChainsTotalTardinessDec ∈ Cslib.Complexity.NP :=
  mptFlowShopTwoMachinesUnitChainsTotalTardiness_mem_NP

-- Both jobs are due at time one. Only job one needs a ticket, for slot one.
private def chain : Input := ([[0]], [1, 1], [(0, 1)], 1)

private def indices : Indices := [(0, []), (1, [0]), (2, [0, 0])]

example : Accept chain (indices, [[0], [1]], [(1, 1)]) := by
  simp [Accept, Closed, Has, stages, arcs, timing, account, Each, start, chain, indices]

-- A ticket for the wrong job cannot pay for the late slot.
example : ¬ Accept chain (indices, [[0], [1]], [(0, 1)]) := by
  simp [Accept, account, Each, start, chain, indices]

-- Omitting index one would skip the late job. The downward-closure check prevents this.
example : ¬ Closed [(0, []), (2, [0, 0])] := by
  simp [Closed]

-- Distinct stages may not list the same set, even with different multiplicities.
example : ¬ stages indices [[0], [0, 0]] := by
  simp [stages, Each, indices]

-- A zero-job instance can have a stage that uses no machine.
example : Accept ([[]], [], [], 0) (indices, [], []) := by
  simp [Accept, Closed, Has, stages, arcs, timing, account, Each, indices]

end MetaMathlibExt.Complexity.NPComplete.MPTFlowShopTwoMachinesUnitChainsTotalTardiness
