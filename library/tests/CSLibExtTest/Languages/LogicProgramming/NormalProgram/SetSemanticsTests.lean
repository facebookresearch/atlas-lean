/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.LogicProgramming.NormalProgram.SetSemantics
import Mathlib.Algebra.Ring.Parity

/-!
# Tests for finite ground normal programs over arbitrary sets of atoms

A program over the natural numbers with atoms among `0, …, 5`, positive and negated body atoms,
read in the infinite interpretation of the even numbers through its trace `{0, 2, 4}`: it is a model
and `T_P` of the even numbers is `{0, 2, 4}`. Truncating the even numbers to `{0, 2}`, which misses
the atom `4` of the program, gives a different answer: the negated body atom `4` of the rule
`5 ← 0, not 4` then no longer blocks it. The odd numbers are not a model. Also: finite agreement on
`p ← not q`, the pre-fixed-point characterization, and non-monotonicity of `T_P` on sets of atoms.
-/

namespace CSLibExtTest.Languages.LogicProgramming.NormalProgram.SetSemantics

open Cslib.LogicProgramming Cslib.LogicProgramming.NormalProgram

/-! ## An infinite interpretation -/

/-- `0. 2 ← 0, not 1. 4 ← 2, not 5. 1 ← 3. 5 ← 0, not 4.` -/
private def evenProg : NormalProgram ℕ :=
  {.ofLists 0 [] [], .ofLists 2 [0] [1], .ofLists 4 [2] [5], .ofLists 1 [3] [],
    .ofLists 5 [0] [4]}

/-- The even numbers. -/
private def evens : Set ℕ := {n | Even n}

theorem t13_atoms : evenProg.atoms = {0, 1, 2, 3, 4, 5} := by
  decide

theorem t13_trace : evenProg.trace evens = {0, 2, 4} := by
  ext a
  simp only [trace, Finset.mem_filter, t13_atoms, Finset.mem_insert,
    Finset.mem_singleton, evens, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hmem, hev⟩
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd hev (by decide)
    · exact Or.inr (Or.inl rfl)
    · exact absurd hev (by decide)
    · exact Or.inr (Or.inr rfl)
    · exact absurd hev (by decide)
  · rintro (rfl | rfl | rfl)
    · exact ⟨Or.inl rfl, ⟨0, rfl⟩⟩
    · exact ⟨Or.inr (Or.inr (Or.inl rfl)), ⟨1, rfl⟩⟩
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), ⟨2, rfl⟩⟩

theorem t13_isModel : evenProg.IsModel evens := by
  rw [isModel_iff_isFinModel_trace, t13_trace]
  decide

theorem t13_immediateConsequence : evenProg.immediateConsequence evens = {0, 2, 4} := by
  rw [immediateConsequence_eq_trace, t13_trace]
  have h : evenProg.finImmediateConsequence {0, 2, 4} = {0, 2, 4} := by decide
  rw [h]
  ext a
  simp

theorem t13_not_isModel_odds : ¬evenProg.IsModel {n | Odd n} := by
  intro h
  have hm : GroundRule.ofLists 0 [] [] ∈ evenProg := by decide
  have hs := h _ hm
  have hb : (GroundRule.ofLists 0 [] []).BodyHolds {n | Odd n} := by
    simp [GroundRule.BodyHolds, GroundRule.ofLists]
  have hh := hs hb
  simp [GroundRule.ofLists] at hh

theorem t13_truncation_not_isFinModel : ¬evenProg.IsFinModel {0, 2} := by
  decide

theorem t13_truncation_finImmediateConsequence :
    evenProg.finImmediateConsequence {0, 2} = {0, 2, 4, 5} := by
  decide

theorem t13_truncation_ne :
    (evenProg.finImmediateConsequence {0, 2} : Set ℕ) ≠ evenProg.immediateConsequence evens := by
  rw [t13_truncation_finImmediateConsequence, t13_immediateConsequence]
  intro h
  have h5 : (5 : ℕ) ∈ (({0, 2, 4, 5} : Finset ℕ) : Set ℕ) := by simp
  have h5n : (5 : ℕ) ∉ ({0, 2, 4} : Set ℕ) := by simp
  rw [h] at h5
  exact h5n h5

/-! ## Finite agreement, pre-fixed points and non-monotonicity -/

/-- Three propositional atoms. -/
private inductive Atom
  | p
  | q
  | r
  deriving DecidableEq

open Atom

/-- The one-rule program `p ← not q`. -/
private def negOne : NormalProgram Atom := {.ofLists p [] [q]}

theorem t12_coe_trace : (evenProg.trace evens : Set ℕ) = evens ∩ evenProg.atoms := by
  exact coe_trace _ _

theorem t12_isModel_coe : negOne.IsModel ({p} : Finset Atom) ↔ negOne.IsFinModel {p} := by
  exact isModel_coe_iff _ _

theorem t12_immediateConsequence_coe :
    negOne.immediateConsequence ({q} : Finset Atom) = negOne.finImmediateConsequence {q} := by
  exact immediateConsequence_coe _ _

theorem t12_set_prefixed_point : evenProg.immediateConsequence evens ⊆ evens := by
  exact isModel_iff_immediateConsequence_subset.mp t13_isModel

theorem t14_immediateConsequence_empty : negOne.immediateConsequence ∅ = {p} := by
  have h0 : (∅ : Set Atom) = ((∅ : Finset Atom) : Set Atom) := by simp
  rw [h0, immediateConsequence_coe]
  have h1 : negOne.finImmediateConsequence ∅ = {p} := by decide
  rw [h1]
  ext a
  simp

theorem t14_immediateConsequence_univ : negOne.immediateConsequence Set.univ = ∅ := by
  ext a
  simp [NormalProgram.immediateConsequence, GroundRule.BodyHolds, negOne,
    GroundRule.ofLists]

theorem t14_not_monotone : ¬Monotone negOne.immediateConsequence := by
  intro h
  have hsub : (∅ : Set Atom) ⊆ Set.univ := Set.empty_subset _
  have hmono := h hsub
  rw [t14_immediateConsequence_empty, t14_immediateConsequence_univ] at hmono
  have hm : p ∈ ({p} : Set Atom) := by simp
  have hf := hmono hm
  simp at hf

end CSLibExtTest.Languages.LogicProgramming.NormalProgram.SetSemantics
