/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.ConjunctiveQueryBagContainment
public import Mathlib.Tactic.FinCases

/-! # Regression tests for conjunctive-query bag containment -/

@[expose] public section

namespace Cslib.Databases.ConjunctiveQueryBagContainmentTests

open Cslib.Databases.ConjunctiveQueries
open Cslib.Databases.ConjunctiveQueries.BagContainment

private def oneAtom : CQ := ⟨[0], [(0, [0])]⟩
private def repeated : CQ := ⟨[0], [(0, [0]), (0, [0])]⟩

private def cover : OntoOccurrences repeated oneAtom id where
  head_eq := rfl
  position := fun _ => ⟨0, by decide⟩
  onto := by
    intro j
    refine ⟨⟨0, by decide⟩, ?_⟩
    apply Fin.ext
    have hj : j.val < 1 := j.isLt
    change 0 = j.val
    omega
  atom_eq := by
    intro i
    change Fin 2 at i
    fin_cases i
    · rfl
    · rfl

private def copies : BagDB 0 where
  support := {(0, [0])}
  toFun f := if f = (0, [0]) then 2 else 0
  mem_support_toFun f := by
    by_cases h : f = (0, [0])
    · simp [h]
    · simp [h]

example (D : BagDB 0) (t : List (Fin 1)) :
    answerMultiplicity D oneAtom t ≤ answerMultiplicity D repeated t :=
  answerMultiplicity_le_of_onto (by decide) (by decide) cover D t

-- Repetition multiplies counts rather than treating the body as a set.
example : answerMultiplicity copies oneAtom [0] = 2 := by decide
example : answerMultiplicity copies repeated [0] = 4 := by decide
example : ¬ answerMultiplicity copies repeated [0] ≤ answerMultiplicity copies oneAtom [0] := by
  decide

-- A tuple with zero input multiplicity contributes no answers, even with repeated atoms.
example : answerMultiplicity (0 : BagDB 0) repeated [0] = 0 := by decide

end Cslib.Databases.ConjunctiveQueryBagContainmentTests
