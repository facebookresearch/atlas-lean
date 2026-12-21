/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsWeightedCompletionMemNP

/-!
# Tests of weighted MPT open-shop certificates
-/

namespace CSLibExtTest.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsWeightedCompletion

open MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsWeightedCompletion

-- The first job has weight zero, but the second must still wait for it.
private def chain : Instance := (2, [[0]], [([1], 0), ([1], 7)], [(0, 1)], 14)

example : Valid chain ([0, 1, 2], [[0], [1]], [1, 2], [0, 0, 14]) := by
  simp [Valid, Span, Layout, Arcs, Conflicts, Ledger, Loop, slot, chain, List.getD]

-- Charging only for one time unit of the second job understates its cost.
example : ¬ Ledger chain ([0, 1, 2], [[0], [1]], [1, 2], [0, 0, 7]) := by
  unfold Ledger Loop slot
  decide

-- Running the second job first meets the budget but violates the arc.
example : ¬ Ledger chain ([0, 1, 2], [[1], [0]], [2, 1], [0, 0, 7]) := by
  unfold Ledger Loop slot
  decide

-- Omitting a job index is detected even if the final budget index is present.
example : ¬ Span [0, 2] chain.2.2.1.length := by unfold Span; decide

-- Distinct stages may use a common machine. That machine cannot serve both jobs at once.
example : ¬ Conflicts (2, [[0], [0, 1]], [([1, 1], 1), ([1, 1], 1)], [], 4)
    ([0, 1, 2], [[0, 1], [1, 0]], [2, 2], [0, 2, 4]) := by
  unfold Conflicts Loop slot
  decide

example : multiprocessorTaskOpenShopChainsWeightedCompletionDec ∈ Cslib.Complexity.NP :=
  multiprocessorTaskOpenShopChainsWeightedCompletion_mem_NP

end CSLibExtTest.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsWeightedCompletion
