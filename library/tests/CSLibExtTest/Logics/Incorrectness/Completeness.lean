/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Incorrectness.Completeness
import Mathlib.Data.Set.Finite.Lattice

/-!
# Tests for relative completeness of incorrectness logic
-/

open IncorrectnessLogic

-- Invariance under changing one variable at a time does not give finite support.
example : ∃ p : Assertion ℕ ℕ, (∀ x, Fresh p x) ∧ ¬ FinitelySupported p := by
  refine ⟨{σ | {x | σ x ≠ 0}.Finite}, fun x σ v => ?_, ?_⟩
  · have h (y : ℕ) (hy : y ≠ x) : update σ x v y = σ y := by simp [update, hy]
    constructor <;> intro hf <;> refine (hf.insert x).subset fun y hy => ?_
    all_goals
      by_cases he : y = x
      · exact Or.inl he
      · exact Or.inr (by simpa [h y he] using hy)
  · classical
    rintro ⟨S, hS, h⟩
    let τ : State ℕ ℕ := fun x => if x ∈ S then 0 else 1
    have hzero : (0 : State ℕ ℕ) ∈ {σ : State ℕ ℕ | {x | σ x ≠ 0}.Finite} := by simp
    have hτ : {x | τ x ≠ 0}.Finite :=
      (iff_of_eq (h (x := 0) (y := τ) fun x hx => by simp [τ, hx])).mp hzero
    refine hS.infinite_compl (hτ.subset fun x hx => ?_)
    have hx' : x ∉ S := hx
    simp [τ, hx']

-- Derive a triple with an error outcome from its truth alone.
private def isOne : Test ℕ ℕ := ⟨1, fun _ => .var 0, fun v => v 0 == 1⟩

example : Derivable {σ : State ℕ ℕ | σ 0 = 0}
    (.seq (.nondet 0) (.seq (.assume isOne) .error)) .er {σ | σ 0 = 1} := by
  have h (n : ℕ) : FinitelySupported {σ : State ℕ ℕ | σ 0 = n} :=
    ⟨{0}, Set.finite_singleton 0, fun σ τ he => congrArg (· = n) (he 0 rfl)⟩
  refine (derivable_sound_and_relatively_complete ⟨.refl ℕ⟩).2 _ _ _ _ (h 0) (h 1) ?_
  intro τ hτ
  have hB : isOne.eval τ = true := by
    simpa [isOne, Test.eval, Expr.eval] using hτ
  refine ⟨update τ 0 0, by simp [update], Or.inl ⟨τ, ⟨rfl, τ 0, by simp [update]⟩, ?_⟩⟩
  exact Or.inl ⟨τ, ⟨rfl, rfl, hB⟩, rfl, rfl⟩
