/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.AutomatedReasoning.WordEquationsWithLength.OneTerminalFormulas

/-!
# One-terminal formulas and shared witnesses
-/

namespace Cslib.AutomatedReasoning.WordEquationsWithLength.Tests

open StringConstraints OneTerminalFormula

private def emptyWord : OneTerminalFormula (0 : Fin 2) 1 :=
  .atom ⟨[.inr 0], []⟩ (by simp [WordEq.IsOneTerminal])

private def oneLetter : OneTerminalFormula (0 : Fin 2) 1 :=
  .atom ⟨[.inr 0], [.inl 0]⟩ (by simp [WordEq.IsOneTerminal])

-- The restriction applies on the right as well as on the left.
example : ¬ (⟨[.inr 0], [.inl 1]⟩ : WordEq (Fin 2) (Fin 1)).IsOneTerminal 0 := by
  simp [WordEq.IsOneTerminal]

-- Each leaf has a witness, but no single word solves both.
example : emptyWord.Satisfiable [] ∧ oneLetter.Satisfiable [] ∧
    ¬ (emptyWord.and oneLetter).Satisfiable [] := by
  refine ⟨⟨fun _ => [], ?_⟩, ⟨fun _ => [0], ?_⟩, ?_⟩
  · simp [SatisfiedBy, emptyWord, toFormula, WordEq.Satisfies, evalWord, LengthConstraint.Realize]
  · simp [SatisfiedBy, oneLetter, toFormula, WordEq.Satisfies, evalWord, LengthConstraint.Realize]
  rw [satisfiable_and_iff]
  rintro ⟨σ, ⟨he, _⟩, hl, _⟩
  have h : σ 0 = [] := by simpa [emptyWord, toFormula, WordEq.Satisfies, evalWord] using he
  simp [oneLetter, toFormula, WordEq.Satisfies, evalWord, h] at hl

private def lengthOne : LinearExpr 1 := ⟨-1, [(0, 1)]⟩

-- The equation forcing erasure is incompatible with length one.
example : ¬ emptyWord.Satisfiable [lengthOne] := by
  unfold emptyWord
  erw [satisfiable_atom_iff, satisfiable_length]
  rintro ⟨σ, he, hc⟩
  have h : σ 0 = [] := by simpa [WordEq.Satisfies, evalWord] using he
  have hl := hc lengthOne (List.mem_singleton_self _)
  simp [LinearExpr.Holds, LinearExpr.eval, lengthOne, h] at hl

example : (emptyWord.or oneLetter).Satisfiable [lengthOne] := by
  rw [satisfiable_or_iff]
  right
  refine ⟨fun _ => [0], ?_, ?_⟩
  · simp [oneLetter, toFormula, WordEq.Satisfies, evalWord]
  · intro e he
    rw [List.mem_singleton.mp he]
    rfl

-- The variable may contain the other letter even when the only permitted terminal is 0.
example : (atom (letter := (0 : Fin 2)) (n := 1) ⟨[.inr 0], [.inr 0]⟩
    (by simp [WordEq.IsOneTerminal])).SatisfiedBy [lengthOne] (fun _ => [1]) := by
  refine ⟨?_, ?_⟩
  · simp [toFormula, WordEq.Satisfies]
  · intro e he
    rw [List.mem_singleton.mp he]
    rfl

example : Binary.decodeSignedField (Binary.signedField (-17) ++ [true, false]) =
    some (-17, [true, false]) := by decide

#print axioms OneTerminalFormula.satisfiable_atom_iff
#print axioms Binary.decodeSignedField_signedField_append

end Cslib.AutomatedReasoning.WordEquationsWithLength.Tests
