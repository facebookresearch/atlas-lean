/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Automata.ReachableSetTests

/-! # All versus only versus exactly the final states -/

-- A single letter may lead to both a final and a nonfinal state; another letter kills every run.
private def fork : NFA Bool Bool where
  start := {false}
  accept := {true}
  step _ a := if a then Set.univ else ∅

private theorem fork_true : fork.eval [true] = Set.univ := by
  ext q
  simp [NFA.eval_singleton, fork, NFA.stepSet_singleton]

private theorem fork_false : fork.eval [false] = ∅ := by
  ext q
  simp [NFA.eval_singleton, fork, NFA.stepSet_singleton]

example : fork.accept ⊆ fork.eval [true] ∧ ¬ fork.eval [true] ⊆ fork.accept := by
  rw [fork_true]
  refine ⟨Set.subset_univ _, fun h => ?_⟩
  exact Bool.false_ne_true (h (Set.mem_univ false))

-- Only final states are reachable vacuously, but not all of them, and no run accepts.
example : fork.eval [false] ⊆ fork.accept ∧ ¬ fork.accept ⊆ fork.eval [false] := by
  rw [fork_false]
  exact ⟨Set.empty_subset _, fun h => h (show true ∈ fork.accept from rfl)⟩

example : ∃ M : NFA (Fin 3) (Fin 3), ∀ {τ : Type} [Fintype τ] (D : DFA (Fin 3) τ),
    (∀ w, w ∈ D.accepts ↔ M.eval w = M.accept) → 8 ≤ Fintype.card τ :=
  NFA.exists_exact_final_states_lower_bound 3
