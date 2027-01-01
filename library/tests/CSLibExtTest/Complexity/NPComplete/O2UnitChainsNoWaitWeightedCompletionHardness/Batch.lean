/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.NPComplete.O2UnitChainsNoWaitWeightedCompletionHardness.Batch

open MetaMathlibExt.Complexity.NPComplete.O2UnitChainsNoWaitWeightedCompletion

example : 2 = 2 * (min 2 1 / 2) + 1 ∨ 1 = 2 * (min 2 1 / 2) + 1 :=
  common_tick (by decide)

example : O2UnitChainsNoWaitWeightedCompletionFeasible ([2, 3], [], 10) := by
  apply (feasible_iff_slots [2, 3] [] 5).mpr
  refine ⟨fun _ => 0, ?_, (fun _ _ h => by cases h), ?_⟩
  · intro t
    exact (Finset.card_filter_le _ _).trans (by simp)
  · decide
