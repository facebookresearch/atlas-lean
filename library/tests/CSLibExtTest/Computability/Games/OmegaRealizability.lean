/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Games.OmegaRealizability

/-! # Tests for realizability of specifications over infinite words -/

namespace Cslib.Games

open Automata

-- At every position, the input and output propositions must have the same truth value.
private def echoSpec : ωLanguage (Set Unit × Set Unit) :=
  .ofSet {w | ∀ n, (w n).2 = (w n).1}

private def echo : MealyMachine Unit (Set Unit) (Set Unit) where
  start := ()
  step _ a := ((), a)

-- The one-state machine echoes the current valuation, regardless of the preceding prefix.
private theorem echo_mealy : OmegaFiniteStateRealizable echoSpec := by
  apply OmegaFiniteStateRealizable.of_mealy echo
  intro x
  change ∀ n : ℕ, (echo.step (echo.runState echo.start (x.take n)) (x n)).2 = x n
  intro n
  rfl

-- The last letter of the nonempty prefix works even without a machine representation.
example : OmegaRealizable echoSpec := by
  apply OmegaRealizable.of_strategy (fun xs ↦ xs.val.getLast xs.property)
  intro x
  change ∀ n : ℕ, (x.take (n + 1)).getLast _ = x n
  intro n
  simp only [ωSequence.take_succ', List.getLast_concat]

-- At time zero both constant input streams have empty history, yet require different outputs.
example : ¬ OmegaEarlierInputRealizable echoSpec := by
  intro h
  obtain ⟨o, ho⟩ := h.exists_initial_output
  let x₀ := ωSequence.const (∅ : Set Unit)
  let x₁ := ωSequence.const (Set.univ : Set Unit)
  obtain ⟨y₀, hy₀, he₀⟩ := ho x₀
  obtain ⟨y₁, hy₁, he₁⟩ := ho x₁
  have h₀ : y₀ 0 = ∅ := (he₀ : ∀ n : ℕ, y₀ n = x₀ n) 0
  have h₁ : y₁ 0 = Set.univ := (he₁ : ∀ n : ℕ, y₁ n = x₁ n) 0
  exact Set.empty_ne_univ (h₀.symm.trans (hy₀.trans (hy₁.symm.trans h₁)))

-- An unconstrained specification accepts the outcome of any Mealy machine, even when
-- there are no propositions and the only valuation is empty.
example : OmegaFiniteStateRealizable (⊤ : ωLanguage (Set Empty × Set Empty)) := by
  apply OmegaFiniteStateRealizable.of_mealy (Q := Unit) ⟨fun _ _ ↦ ((), ∅), ()⟩
  intro x
  simp

-- Client: a finite-state witness can be used as an unrestricted witness.
example : OmegaRealizable echoSpec := echo_mealy.omegaRealizable

-- Importer regression: the exposed definition accepts a strategy directly, without a helper.
example : OmegaEarlierInputRealizable (⊤ : ωLanguage (Set Unit × Set Unit)) := by
  refine ⟨fun _ ↦ ∅, ?_⟩
  intro x
  simp

end Cslib.Games
