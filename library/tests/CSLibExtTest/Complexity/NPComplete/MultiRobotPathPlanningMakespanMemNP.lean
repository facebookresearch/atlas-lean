/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultiRobotPathPlanningMakespanMemNP
import CSLibExt.Complexity.NPComplete.MultiRobotPathPlanningMakespan.Diameter

open MetaMathlibExt.Complexity.NPComplete.MultiRobotPathPlanningMakespan

example : multiRobotPathPlanningMakespanDec ∈ Cslib.Complexity.NP :=
  multiRobotPathPlanningMakespan_mem_NP

-- The second robot must vacate the middle site before the first enters it.
example : Allowed (![0, 1] : Fin 2 → Fin 3) ![1, 2] 0 := by
  apply Ranked.allowed (a := ![1, 0])
  · unfold Ranked
    decide
  · decide

-- An exchange in one step would need a strict decrease in both directions.
example : ¬ ∃ a, Ranked (![0, 1] : Fin 2 → Fin 3) ![1, 0] a := by
  rintro ⟨a, h⟩
  exact lt_asymm (h 0 (by decide) 1 rfl).2 (h 1 (by decide) 0 rfl).2

-- The occupied component may be full even when the graph has a spare vertex. Neither the
-- binary deadline nor the name of the isolated site has to be unrolled into the schedule.
example (n t : ℕ) : ShortPlan (n + 2, [], [(n, n)], t) := by
  apply shortPlan_of_feasible component_bound
  refine ⟨0, Nat.zero_le _, fun _ _ => ⟨n, by dsimp; omega⟩, ?_, ?_, ?_, ?_⟩
  · intro r; change Fin 1 at r; rw [Fin.eq_zero r]; rfl
  · intro r; change Fin 1 at r; rw [Fin.eq_zero r]; rfl
  · exact fun _ _ (a b : Fin 1) _ => Subsingleton.elim a b
  · exact fun _ h => (Nat.not_lt_zero _ h).elim

#print axioms multiRobotPathPlanningMakespan_mem_NP
