/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.Parameterized.BussReduction
import Mathlib.Combinatorics.SimpleGraph.Star

/-! Concrete runs and deletion choices for Buss's reduction. -/

set_option autoImplicit false

open Cslib.Complexity.BussReduction SimpleGraph

namespace BussReductionTests

example : Run (⊥ : SimpleGraph (Fin 1)) (-1) none :=
  ⟨start (-1), .refl, show Reject _ _ from Or.inl (by decide)⟩

-- A remaining edge forces rejection even though either endpoint exceeds the budget.
example : Run (⊤ : SimpleGraph (Fin 2)) 0 none := by
  refine ⟨start 0, .refl, ?_⟩
  change Reject _ _
  unfold Reject
  decide

private def leaves : State (Fin 3) := ⟨Finset.univ.erase 0, 0⟩

private theorem remove_center : Step (starGraph (0 : Fin 3)) (start 1) leaves := by
  refine ⟨?_, ⟨0, Finset.mem_univ _⟩, Or.inr ⟨?_, rfl⟩⟩
  · unfold Reject
    decide
  · decide

-- The center deletion makes both leaves isolated. Either may go next, at zero cost.
private theorem remove_left : Step (starGraph (0 : Fin 3)) leaves ⟨leaves.active.erase 1, 0⟩ := by
  refine ⟨?_, ⟨1, by decide⟩, Or.inl ⟨?_, rfl⟩⟩
  · unfold Reject
    decide
  · decide

example : Step (starGraph (0 : Fin 3)) leaves ⟨leaves.active.erase 2, 0⟩ := by
  refine ⟨?_, ⟨2, by decide⟩, Or.inl ⟨?_, rfl⟩⟩
  · unfold Reject
    decide
  · decide

-- The run with the left leaf first returns the empty graph at budget zero.
private def lastLeaf : State (Fin 3) := ⟨leaves.active.erase 1, 0⟩

private def emptyState : State (Fin 3) := ⟨lastLeaf.active.erase 2, 0⟩

example : Run (starGraph (0 : Fin 3)) 1
    (some ⟨emptyState.active, emptyState.graph (starGraph 0), 0⟩) := by
  have h : Step (starGraph (0 : Fin 3)) lastLeaf emptyState := by
    refine ⟨?_, ⟨2, by decide⟩, Or.inl ⟨?_, rfl⟩⟩
    · unfold Reject
      decide
    · decide
  refine ⟨emptyState, .tail (.tail (.single remove_center) remove_left) h,
    (done_iff _ _).2 ?_, rfl⟩
  unfold Reject
  decide

-- Two disjoint edges remain at budget one. This run returns the graph because
-- every degree is exactly one.
private abbrev matching : SimpleGraph (Fin 4) :=
  fromRel (fun i j ↦ i.val / 2 = j.val / 2)

example : ((start 1).graph matching).edgeFinset.card = 2 := by decide

example : Run matching 1 (some ⟨Finset.univ, (start 1).graph matching, 1⟩) := by
  refine ⟨start 1, .refl, (done_iff _ _).2 ?_, rfl⟩
  unfold Reject
  decide

end BussReductionTests
