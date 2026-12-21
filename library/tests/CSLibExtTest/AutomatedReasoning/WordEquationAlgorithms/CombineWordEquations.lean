/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.AutomatedReasoning.WordEquationAlgorithms.CombineWordEquations

/-! # Tests for combining word equations with two markers -/

namespace Cslib.AutomatedReasoning.StringConstraints

open WordEq

-- Check association definitionally: the appended tail must not be copied.
example (word marker tail : List Bool) :
    emitSystemBlock id marker [word] tail = word ++ (marker ++ tail) := rfl

example (word marker tail : List Bool) :
    (emitSystemBlockCounted id marker [word] tail).1 = word ++ (marker ++ tail) := rfl

private def records : List (WordEq Bool Unit) :=
  [⟨[.inr (), .inl false], [.inl true]⟩, ⟨[], [.inr (), .inl true]⟩]

example : (combineSystem false true records).lhs =
    [.inr (), .inl false, .inl false, .inl false, .inl true, .inr (), .inl true,
      .inr (), .inl false, .inl true, .inl true] := by
  decide +kernel

example : (combineSystem false true records).rhs =
    [.inl true, .inl false, .inr (), .inl true, .inl false, .inr (), .inl false,
      .inl true, .inl true, .inr (), .inl true, .inl true] := by
  decide +kernel

example : (combineSystem false true records).lhs.length +
    (combineSystem false true records).rhs.length = 23 := by
  decide +kernel

example : systemSymbols records = 5 := by
  decide +kernel

example :
    let computed := (combineSystemCounted false true records).1
    let reference := combineSystem false true records
    (computed.lhs, computed.rhs) = (reference.lhs, reference.rhs) := by
  decide +kernel

example : (combineSystemCounted false true records).2 = 41 := by
  decide +kernel

example : (combineSystemCounted false true ([] : List (WordEq Bool Unit))).2 = 6 := by
  decide +kernel

example : ((combineSystem false true [] : WordEq Bool Unit).lhs,
    (combineSystem false true [] : WordEq Bool Unit).rhs) = ([], []) := by
  decide +kernel

-- Individual lengths disagree but their totals agree. If the markers coincide,
-- the two unsatisfied equations nevertheless collapse to a satisfied equation.
private def swapped : List (WordEq Bool Empty) :=
  [⟨[], [.inl false]⟩, ⟨[.inl false], []⟩]

example : (combineSystem false true swapped).groundSatB = false := by
  decide +kernel

example : (combineSystem false false swapped).groundSatB = true := by
  decide +kernel

example : ¬(∀ e ∈ swapped, e.Satisfies Empty.elim) := by
  intro h
  have heq : ([] : List Bool) = [false] := h ⟨[], [.inl false]⟩ (by simp [swapped])
  cases heq

private def fixesVariable : List (WordEq Bool Unit) :=
  [⟨[.inr ()], [.inl true]⟩, ⟨[.inl false, .inr ()], [.inl false, .inl true]⟩]

example : satB (fun _ => [true]) (combineSystem false true fixesVariable).toFormula = true := by
  decide +kernel

example : satB (fun _ => [false]) (combineSystem false true fixesVariable).toFormula = false := by
  decide +kernel

end Cslib.AutomatedReasoning.StringConstraints
