/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.TheoryOfComputation.OmegaRealizability

/-!
# Tests for realizability of specifications over infinite words

The examples use Boolean proposition types. Copying the current input is realizable
and finite-state realizable, but cannot be realized using only earlier inputs.
Delaying each input valuation by one step is earlier-input realizable.

The examples exercise `Cslib.Games.OmegaRealizabilityWanted.omega_realizability_iff`.
-/

namespace CSLibExtTest.TheoryOfComputation.OmegaRealizability

open Cslib Cslib.Games Cslib.Automata Cslib.Games.OmegaRealizabilityWanted

private def copySpec : ωLanguage (Set Bool × Set Bool) :=
  ⟨{w | ∀ n, (w n).2 = (w n).1}⟩

private def copyStrategy (xs : {xs : List (Set Bool) // xs ≠ []}) : Set Bool :=
  xs.val.getLast xs.property

private def copyMachine : MealyMachine Unit (Set Bool) (Set Bool) where
  step _ a := ((), a)
  start := ()

example : OmegaRealizable copySpec := by
  apply (omega_realizability_iff copySpec).1.mpr
  refine ⟨copyStrategy, ?_⟩
  intro x n
  change (x.take (n + 1)).getLast _ = x n
  simp only [ωSequence.take_succ', List.getLast_concat]

example : OmegaFiniteStateRealizable copySpec := by
  apply (omega_realizability_iff copySpec).2.1.mpr
  refine ⟨copyStrategy, ?_, Unit, inferInstance, copyMachine, fun _ ↦ rfl⟩
  intro x n
  change (x.take (n + 1)).getLast _ = x n
  simp only [ωSequence.take_succ', List.getLast_concat]

example : ¬ OmegaEarlierInputRealizable copySpec := by
  intro h
  obtain ⟨f, hf⟩ := (omega_realizability_iff copySpec).2.2.mp h
  have hempty : f [] = ∅ := hf (ωSequence.const ∅) 0
  have huniv : f [] = Set.univ := hf (ωSequence.const Set.univ) 0
  have hmem : true ∈ (∅ : Set Bool) := by
    rw [← hempty, huniv]
    trivial
  exact hmem

private def delaySpec : ωLanguage (Set Bool × Set Bool) :=
  ⟨{w | (w 0).2 = ∅ ∧ ∀ n, (w (n + 1)).2 = (w n).1}⟩

example : OmegaEarlierInputRealizable delaySpec := by
  apply (omega_realizability_iff delaySpec).2.2.mpr
  refine ⟨fun xs ↦ xs.getLast?.getD ∅, ?_⟩
  intro x
  constructor
  · rfl
  · intro n
    change (x.take (n + 1)).getLast?.getD ∅ = x n
    simp only [ωSequence.take_succ', List.getLast?_concat, Option.getD_some]

end CSLibExtTest.TheoryOfComputation.OmegaRealizability
