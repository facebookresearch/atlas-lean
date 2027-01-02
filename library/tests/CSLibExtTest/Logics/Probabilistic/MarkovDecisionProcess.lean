/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Probabilistic.MarkovDecisionProcess
import Mathlib.Probability.ProbabilityMassFunction.Monad

/-!
# Tests for end components

In the one-state process with a single self-loop action, the whole process is an end component,
while the empty set of states with no enabled actions is not.
-/

public section

open Cslib.Probabilistic.MarkovDecisionProcessWanted

/-- The one-state, one-action process that loops at its only state. -/
noncomputable def loopMDP : MDP Unit Unit Unit where
  initial := ()
  transition _ _ := some (PMF.pure ())
  label _ := ∅
  no_deadlocks _ := ⟨(), _, rfl⟩

/-- The whole one-state loop is an end component. -/
example : IsEndComponent loopMDP Set.univ loopMDP.transition := by
  refine ⟨Set.univ_nonempty, fun _ _ _ => Set.mem_univ _, fun _ _ => ⟨(), rfl⟩,
    fun s a p h => ⟨h, fun _ _ => Set.mem_univ _⟩, fun s _ t _ => ?_⟩
  cases s
  cases t
  exact Relation.ReflTransGen.refl

/-- The empty set of states, with nothing enabled, is not an end component. -/
example : ¬ IsEndComponent loopMDP ∅ (fun _ _ => none) := fun h =>
  Set.not_nonempty_empty h.1
