/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.LogicProgramming.NormalProgram.Definite
import CSLibExt.Languages.LogicProgramming.NormalAnswerSets

/-!
# Tests for definite normal programs as sets of definite clauses

The definite program `p. q ← p.` has the same models and `T_P` as its definite clauses. The
one-rule program `p ← not q` is not definite, and dropping its negated body atom changes `T_P`.
-/

namespace CSLibExtTest.Languages.LogicProgramming.NormalProgram.Definite

open Cslib.LogicProgramming Cslib.LogicProgramming.NormalProgram

/-- Three propositional atoms. -/
private inductive Atom
  | p
  | q
  | r
  deriving DecidableEq

open Atom

/-- The definite program `p. q ← p.` -/
private def defProg : NormalProgram Atom := {.ofLists p [] [], .ofLists q [p] []}

/-- The one-rule program `p ← not q`. -/
private def negOne : NormalProgram Atom := {.ofLists p [] [q]}

theorem tD1_isDefinite : defProg.IsDefinite := by
  decide

theorem tD1_toDefiniteClauses : defProg.toDefiniteClauses = {⟨p, []⟩, ⟨q, [p]⟩} := by
  ext c
  simp [toDefiniteClauses, GroundRule.toDefiniteClause, defProg,
    GroundRule.ofLists]

theorem tD2_isModel : defProg.IsModel {p, q} ∧ Cslib.LogicProgramming.IsModel
    defProg.toDefiniteClauses {p, q} := by
  constructor
  · have hcoe : ({p, q} : Set Atom) = (({p, q} : Finset Atom) : Set Atom) := by
      ext a
      simp
    rw [hcoe, isModel_coe_iff]
    decide
  · rw [tD1_toDefiniteClauses]
    intro c hc
    simp at hc
    rcases hc with rfl | rfl
    · intro _
      simp
    · intro _
      simp

theorem tD2_not_isModel : ¬defProg.IsModel {p} ∧ ¬Cslib.LogicProgramming.IsModel
    defProg.toDefiniteClauses {p} := by
  constructor
  · have hcoe : ({p} : Set Atom) = (({p} : Finset Atom) : Set Atom) := by
      ext a
      simp
    rw [hcoe, isModel_coe_iff]
    decide
  · rw [tD1_toDefiniteClauses]
    intro h
    have hc : (⟨q, [p]⟩ : DefiniteClause Atom) ∈
        ({⟨p, []⟩, ⟨q, [p]⟩} : Set (DefiniteClause Atom)) := by simp
    have hs := h _ hc
    have hb : ∀ b ∈ ([p] : List Atom), b ∈ ({p} : Set Atom) := by
      intro b hb
      simp at hb
      subst hb
      simp
    have hq := hs hb
    simp at hq

theorem tD3_immediateConsequence : ∀ I : Set Atom, defProg.immediateConsequence I =
    Cslib.LogicProgramming.immediateConsequence defProg.toDefiniteClauses I := by
  intro I
  exact immediateConsequence_eq_of_isDefinite tD1_isDefinite I

theorem tD4_not_isDefinite : ¬negOne.IsDefinite := by
  decide

theorem tD4_immediateConsequence_ne : negOne.immediateConsequence {q} ≠
    Cslib.LogicProgramming.immediateConsequence negOne.toDefiniteClauses {q} := by
  have hl : negOne.immediateConsequence ({q} : Set Atom) = ∅ := by
    ext a
    simp [NormalProgram.immediateConsequence, GroundRule.BodyHolds, negOne,
      GroundRule.ofLists]
  have hcl : negOne.toDefiniteClauses = ({⟨p, []⟩} : Set _) := by
    ext c
    simp [toDefiniteClauses, GroundRule.toDefiniteClause, negOne,
      GroundRule.ofLists]
  have hr : Cslib.LogicProgramming.immediateConsequence negOne.toDefiniteClauses
      ({q} : Set Atom) = ({p} : Set Atom) := by
    rw [hcl]
    ext a
    simp [Cslib.LogicProgramming.immediateConsequence]
  rw [hl, hr]
  intro h
  have hm : p ∈ ({p} : Set Atom) := by simp
  rw [← h] at hm
  simp at hm

/-- The ground rule's head projection returns the head atom itself. -/
theorem tD8_groundRule_head : (GroundRule.ofLists p [q] [r]).head = p := by
  rfl

/-- The answer-set rule's head projection returns an optional atom: `none` for a constraint. -/
theorem tD9_normalRule_head_none :
    (NormalRule.mk none {p} {q} : NormalRule Atom).head = none := by
  rfl

/-- Both head projections coexist under their distinct names in one environment. -/
theorem tD10_both_heads :
    (GroundRule.ofLists p [q] [r]).head = p ∧
      (NormalRule.mk (some q) {p} ∅ : NormalRule Atom).head = some q := by
  exact ⟨rfl, rfl⟩

end CSLibExtTest.Languages.LogicProgramming.NormalProgram.Definite
