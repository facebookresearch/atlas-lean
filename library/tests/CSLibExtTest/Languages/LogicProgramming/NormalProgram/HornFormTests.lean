/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.LogicProgramming.NormalProgram.HornForm

namespace CSLibExtTest.Languages.LogicProgramming.NormalProgram.HornForm

open Cslib.LogicProgramming

private def fact : DefiniteClause Bool := ⟨true, []⟩
private def single : DefiniteClause Bool := ⟨false, [true]⟩

example : fact.hornFormula = .atom true := rfl

example : single.hornFormula = .imp (.atom true) (.atom false) := rfl

private def repeated : DefiniteClause Bool := ⟨false, [true, false, true]⟩
private def reordered : DefiniteClause Bool := ⟨false, [false, true]⟩

example : repeated.hornFormula =
    .imp (.and (.and (.atom true) (.atom false)) (.atom true)) (.atom false) := rfl

-- The two ground rules coincide after projection, while their formulas differ.
example : repeated.toGroundRule = reordered.toGroundRule ∧
    repeated.hornFormula ≠ reordered.hornFormula := by decide

open Classical in
private noncomputable def rules : GroundDefiniteProgram Bool :=
  {repeated, reordered, fact, single}

example : repeated.hornFormula ∈ rules.hornForm ∧ reordered.hornFormula ∈ rules.hornForm := by
  constructor
  · exact ⟨repeated, by simp [rules], rfl⟩
  · exact ⟨reordered, by simp [rules], rfl⟩

example : rules.toNormalProgram.IsDefinite := rules.isDefinite_toNormalProgram

example : rules.toNormalProgram.IsModel Set.univ :=
  (rules.isModel_toNormalProgram_iff _).mpr fun _ _ _ => trivial

-- Making only true hold violates the clause with the singleton body.
example : ¬ ∀ φ ∈ rules.hornForm, φ.evalBool id = true := by
  intro h
  have hm := (rules.forall_hornForm_iff_isModel id).mp h
  exact Bool.false_ne_true (hm single (by simp [rules]) (by simp [single]))

example : (∅ : GroundDefiniteProgram Empty).hornForm = ∅ := by
  simp [GroundDefiniteProgram.hornForm]

end CSLibExtTest.Languages.LogicProgramming.NormalProgram.HornForm
