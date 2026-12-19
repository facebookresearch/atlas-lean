/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Group.PUnit
import MathlibExt.GroupTheory.DiophantineAbelianPredicates

/-! # Tests for joint satisfiability of group equations and abelianization constraints -/

open MathlibExt.GroupTheory.DiophantineAbelianPredicates

private def variableWord : List ((Fin 1 ⊕ ℕ) × Bool) := [(.inr 0, true)]

private def constraintWord : List ((Fin 1 ⊕ ℕ) × Bool) :=
  [(.inr 0, true), (.inl 0, false)]

/-- The equation `X = 1` is satisfiable by itself. -/
example {A : Type*} [CommGroup A] (g : A) :
    Satisfiable (fun _ : Fin 1 ↦ g) [variableWord] [] := by
  exact ⟨fun _ ↦ 1, by simp [variableWord]⟩

/-- The constraint `ab(X) = ab(g)` is satisfiable by itself. -/
example {A : Type*} [CommGroup A] (g : A) :
    Satisfiable (fun _ : Fin 1 ↦ g) [] [constraintWord] := by
  exact ⟨fun _ ↦ g, by simp [constraintWord]⟩

/-- The two systems cannot be solved with a single assignment when `g ≠ 1`. -/
example {A : Type*} [CommGroup A] (g : A) (hg : g ≠ 1) :
    ¬ Satisfiable (fun _ : Fin 1 ↦ g) [variableWord] [constraintWord] := by
  rintro ⟨x, hx, hconstraint⟩
  have hx0 : x 0 = 1 := by
    simpa [variableWord] using hx variableWord (by simp)
  have h : Group.Abelianization.of (g⁻¹) = 1 := by
    simpa [constraintWord, hx0] using hconstraint constraintWord (by simp)
  have h' : g⁻¹ = 1 := by
    simpa using congrArg (Group.Abelianization.lift (MonoidHom.id A)) h
  exact hg (inv_eq_one.mp h')

private def commutatorWord : List ((Fin 2 ⊕ ℕ) × Bool) :=
  [(.inl 0, true), (.inl 1, true), (.inl 0, false), (.inl 1, false)]

/-- A commutator of constant words is a valid constraint in the abelianization. -/
example : Satisfiable (FreeGroup.of : Fin 2 → FreeGroup (Fin 2)) [] [commutatorWord] := by
  exact ⟨fun _ ↦ 1, by simp [commutatorWord]⟩

/-- On the trivial group every system is satisfiable, so a constant decider works. -/
example : HasDecidableAbelianPredicateProblem (fun _ : Fin 0 ↦ (1 : PUnit.{1})) := by
  refine ⟨?_, ComputablePred.computable_iff.mpr ?_⟩
  · intro g
    exact ⟨1, Subsingleton.elim _ _⟩
  · refine ⟨fun _ ↦ true, Computable.const true, ?_⟩
    funext problem
    apply propext
    constructor
    · intro _
      rfl
    · intro _
      refine ⟨fun _ ↦ 1, ?_, ?_⟩
      · intro _ _
        exact Subsingleton.elim _ _
      · intro word _
        have h : FreeGroup.lift (Sum.elim (fun _ : Fin 0 ↦ (1 : PUnit.{1}))
            (fun _ : ℕ ↦ 1)) (FreeGroup.mk word) = 1 := Subsingleton.elim _ _
        rw [h, map_one]

/-- The empty family cannot generate a nontrivial group. -/
example {G : Type*} [Group G] [Nontrivial G] :
    ¬ HasDecidableAbelianPredicateProblem (fun _ : Fin 0 ↦ (1 : G)) := by
  intro h
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨w, hw⟩ := h.1 g
  have he : w = 1 := Subsingleton.elim _ _
  exact hg (by simpa [he] using hw.symm)
