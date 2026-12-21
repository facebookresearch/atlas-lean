/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesChainsMakespanMemNP

/-! # Boundary cases for the two-machine open-shop verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesChainsMakespan

example : multipurposeOpenShopTwoMachinesChainsMakespanDec ∈ Cslib.Complexity.NP :=
  multipurposeOpenShopTwoMachinesChainsMakespan_mem_NP

-- Touching endpoints are allowed, including on a chain on the same machine.
example : accepts ((2, [[0, 1]], [[2], [1]], 3), [(0, 1)])
    ([0, 1, 2], [0, 1], [[(0, 0, 2)], [(0, 2, 3)]]) := by
  simp [accepts, closed, covers, stagesOk, arcsOk, scheduleOk, each, pairOk, apart, slot, List.getD]

-- An empty interval can lie strictly inside an occupied interval.
example : pairOk [] 0 0 1 0 (0, 1, 1) (0, 0, 3) := by
  unfold pairOk apart
  decide

-- The chain is binding even on different machines.
example : ¬ pairOk [(0, 1)] 0 0 1 0 (0, 0, 2) (1, 1, 3) := by
  unfold pairOk apart
  decide

-- Repeating an arc fails the check on positions, despite increasing ranks.
example : ¬ arcsOk [0, 1, 2] [0, 1] [[0], [0]] [(0, 1), (0, 1)] := by
  unfold arcsOk each
  decide

-- Zero processing times do not allow a directed cycle.
example : ¬ arcsOk [0, 1, 2] [0, 1] [[0], [0]] [(0, 1), (1, 0)] := by
  unfold arcsOk each
  decide

-- Machine lists are compared as sets, not as encodings or sequences.
example : ¬ stagesOk [0, 1, 2] [[0, 1], [1, 0, 1]] [] := by
  unfold stagesOk each
  decide

-- An index list cannot omit the middle job.
example : ¬ closed [0, 2] := by
  unfold closed
  decide

end MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesChainsMakespan
