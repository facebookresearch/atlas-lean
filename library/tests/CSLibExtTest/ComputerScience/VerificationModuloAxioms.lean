/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.VerificationModuloAxioms

/-!
# Tests for verification of uninterpreted programs modulo axioms

`CSLibExtTest.ComputerScience.VerificationModuloAxioms.natSignature` has the natural numbers as
variables, one initial-value constant for each and no other symbols, so its variable type has no
`Fintype` instance. Over it, with no relation symbols and the empty theory, the program that copies
variable `1` to variable `0` is coherent, and `coherentVerificationModulo` holds for it and the
postcondition `0 = 1`. On the two variables of `finSignature`, `verificationModuloAxioms` is
`coherentVerificationModulo`.
-/

open UninterpretedPrograms UninterpretedPrograms.ModuloAxioms

namespace CSLibExtTest.ComputerScience.VerificationModuloAxioms

private def natSignature : Signature ℕ where
  language := FirstOrder.Language.constantsOn ℕ
  algebraic := inferInstance
  initial := id
  initial_injective := Function.injective_id

private def finSignature : Signature (Fin 2) where
  language := FirstOrder.Language.constantsOn (Fin 2)
  algebraic := inferInstance
  initial := id
  initial_injective := Function.injective_id

private abbrev NoRelations : Nat → Type := fun _ => Empty

private def copyProgram : RelationalProgram natSignature NoRelations := .base (.copy 0 1)

-- The only complete execution of `copyProgram` is the copy itself.
private theorem eq_of_mem_executions {ρ : List (RelationalLetter natSignature NoRelations)}
    (hρ : ρ ∈ relationalExecutions natSignature NoRelations copyProgram) :
    ρ = [.inl (.copy 0 1)] := by
  obtain ⟨σ, hσ, rfl⟩ := hρ
  have hσ : σ = [.copy 0 1] := hσ
  simp [hσ]

-- A one-letter execution has no other one-letter prefix.
private theorem eq_of_append_singleton_prefix {α : Type*} {σ : List α} {a b : α}
    (h : (σ ++ [a]).IsPrefix [b]) : a = b := by
  rcases List.prefix_concat_iff.mp (show (σ ++ [a]).IsPrefix ([] ++ [b]) from h) with h | h
  · exact List.singleton_inj.mp (List.append_inj' h rfl).2
  · simp at h

private theorem copy_coherent :
    ProgramCoherentModulo.{0, 0, 0} natSignature NoRelations ∅ copyProgram := by
  intro ρ hρ
  rw [eq_of_mem_executions hρ]
  constructor
  · intro σ x n f args hp
    cases eq_of_append_singleton_prefix hp
  · intro σ c hp
    have he := eq_of_append_singleton_prefix hp
    rcases c with c | c <;> cases he

private theorem copy_correct :
    CorrectModulo.{0, 0, 0} natSignature NoRelations ∅ copyProgram (.base (.equal 0 1)) := by
  intro M _ _ _ _ ρ hρ _
  rw [eq_of_mem_executions hρ]
  simp [RelationalPostcondition.Holds, Postcondition.Holds, symbolicState, algebraicTrace,
    computed, step]

-- The general predicate takes a variable type without a `Fintype` instance.
example : (coherentVerificationModulo.{0, 0, 0} natSignature NoRelations ∅).val
    ⟨copyProgram, copy_coherent⟩ (.base (.equal 0 1)) :=
  ((coherentVerificationModulo.{0, 0, 0} natSignature NoRelations ∅).property _ _).mpr
    copy_correct

-- For finitely many variables, the wanted predicate is the general one.
example : verificationModuloAxioms.{0, 0, 0} finSignature NoRelations ∅ =
    coherentVerificationModulo.{0, 0, 0} finSignature NoRelations ∅ :=
  rfl

end CSLibExtTest.ComputerScience.VerificationModuloAxioms
