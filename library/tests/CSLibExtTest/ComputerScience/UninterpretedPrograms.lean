/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.UninterpretedPrograms

/-!
# Tests for verification of uninterpreted programs

`CSLibExtTest.ComputerScience.UninterpretedPrograms.signature` has three variables and
three initial-value constants.
`CSLibExtTest.ComputerScience.UninterpretedPrograms.model` interprets these constants
as distinct values in `Fin 3`. The private
`CSLibExtTest.ComputerScience.UninterpretedPrograms.copy_correct` proves equality after
copying variable `1` to variable `0`, while
`CSLibExtTest.ComputerScience.UninterpretedPrograms.copy_feasible` supplies feasible
copy executions in that model. Examples apply
`UninterpretedPrograms.verificationProblem_falsePostcondition` to equality, both disjunction
continuations, and negation, and derive feasible counterexamples in a three-element model.
The definitions follow Mathur, Madhusudan and Viswanathan, arXiv:1811.00192v4, §§2–3.
-/

open UninterpretedPrograms

namespace CSLibExtTest.ComputerScience.UninterpretedPrograms

private def signature : Signature (Fin 3) where
  language := FirstOrder.Language.constantsOn (Fin 3)
  algebraic := inferInstance
  initial := id
  initial_injective := Function.injective_id

private instance model : signature.language.Structure (Fin 3) :=
  FirstOrder.Language.constantsOn.structure id

private theorem copy_correct :
    Correct signature (.copy 0 1) (.equal 0 1) := by
  intro M _ _ ρ hρ _
  have hρ : ρ = [.copy 0 1] := hρ
  subst ρ
  simp [Postcondition.Holds, computed, step]

private theorem copy_feasible (a b : Fin 3) : Feasible signature (Fin 3) [.copy a b] := by
  constructor
  all_goals
    rintro p ⟨σ, x, y, hp, _⟩
    change (σ ++ [_]).IsPrefix ([] ++ [Letter.copy (S := signature) a b]) at hp
    rcases List.prefix_concat_iff.mp hp with hp | hp
    · have he := (List.append_inj' hp rfl).2
      cases he
    · simp at hp

example : NoFeasibleExecution.{0, 0, 0} signature
    (violationProgram signature (.copy 0 1) (.equal 0 1)) :=
  (verificationProblem_falsePostcondition signature _ _).mp copy_correct

example : NoFeasibleExecution.{0, 0, 0} signature
    (violationProgram signature (.copy 0 1) (.disj (.equal 0 1) (.equal 0 2))) := by
  apply (verificationProblem_falsePostcondition signature _ _).mp
  intro M _ _ ρ hρ hf
  exact Or.inl (copy_correct M ρ hρ hf)

example : NoFeasibleExecution.{0, 0, 0} signature
    (violationProgram signature (.copy 0 1) (.disj (.equal 0 2) (.equal 0 1))) := by
  apply (verificationProblem_falsePostcondition signature _ _).mp
  intro M _ _ ρ hρ hf
  exact Or.inr (copy_correct M ρ hρ hf)

example : NoFeasibleExecution.{0, 0, 0} signature
    (violationProgram signature (.assume (.different 0 1)) (.neg (.equal 0 1))) := by
  apply (verificationProblem_falsePostcondition signature _ _).mp
  intro M _ _ ρ hρ hf
  have hρ : ρ = [.assume (.different 0 1)] := hρ
  subst ρ
  have hn := hf.2 _ ⟨[], 0, 1, List.prefix_rfl, rfl⟩
  simpa [Postcondition.Holds, computed, step] using hn

example : ∃ ρ ∈ executions signature (.copy 0 1),
    Feasible signature (Fin 3) ρ ∧
      ¬ (Postcondition.equal 0 2).Holds
        (fun x => evaluate signature (M := Fin 3) (computed signature ρ x)) ∧
      (Postcondition.equal 0 1).Holds
        (fun x => evaluate signature (M := Fin 3) (computed signature ρ x)) := by
  refine ⟨[.copy 0 1], rfl, copy_feasible 0 1, ?_, copy_correct (Fin 3) _ rfl (copy_feasible 0 1)⟩
  have hn : evaluate signature (M := Fin 3) ((signature.initial 1).term) ≠
      evaluate signature (M := Fin 3) ((signature.initial 2).term) := by
    change (1 : Fin 3) ≠ 2
    decide
  simpa [Postcondition.Holds, computed, step] using hn

example : Feasible signature (Fin 3) [.assume (.different 0 1)] := by
  constructor
  · rintro p ⟨σ, x, y, hp, _⟩
    change (σ ++ [_]).IsPrefix ([] ++ [Letter.assume (S := signature) (.different 0 1)]) at hp
    rcases List.prefix_concat_iff.mp hp with hp | hp
    · have he := (List.append_inj' hp rfl).2
      cases he
    · simp at hp
  · rintro p ⟨σ, x, y, hp, rfl⟩
    change (σ ++ [_]).IsPrefix ([] ++ [Letter.assume (S := signature) (.different 0 1)]) at hp
    rcases List.prefix_concat_iff.mp hp with hp | hp
    · obtain ⟨rfl, hs⟩ := List.append_inj' hp rfl
      simp only [List.singleton_inj, Letter.assume.injEq, Condition.different.injEq] at hs
      rcases hs with ⟨rfl, rfl⟩
      change (0 : Fin 3) ≠ 1
      decide
    · simp at hp

example : ¬ NoFeasibleExecution.{0, 0, 0} signature
    (violationProgram signature (.copy 2 1) (.equal 0 1)) := by
  intro h
  have hc := (verificationProblem_falsePostcondition signature _ _).mpr h
  have he := hc (Fin 3) [.copy 2 1] rfl (copy_feasible 2 1)
  have hn : evaluate signature (M := Fin 3) ((signature.initial 0).term) ≠
      evaluate signature (M := Fin 3) ((signature.initial 1).term) := by
    change (0 : Fin 3) ≠ 1
    decide
  exact hn (by simpa [Postcondition.Holds, computed, step] using he)

example : ¬ NoFeasibleExecution.{0, 0, 0} signature
    (violationProgram signature (.copy 2 1) (.disj (.equal 0 1) (.equal 0 2))) := by
  intro h
  have hc := (verificationProblem_falsePostcondition signature _ _).mpr h
  have he := hc (Fin 3) [.copy 2 1] rfl (copy_feasible 2 1)
  have hn : evaluate signature (M := Fin 3) ((signature.initial 0).term) ≠
      evaluate signature (M := Fin 3) ((signature.initial 1).term) := by
    change (0 : Fin 3) ≠ 1
    decide
  have he : evaluate signature (M := Fin 3) ((signature.initial 0).term) =
      evaluate signature (M := Fin 3) ((signature.initial 1).term) := by
    simpa [Postcondition.Holds, computed, step] using he
  exact hn he

example : ¬ NoFeasibleExecution.{0, 0, 0} signature
    (violationProgram signature (.copy 0 1) (.neg (.equal 0 1))) := by
  intro h
  have hc := (verificationProblem_falsePostcondition signature _ _).mpr h
  have hf := copy_feasible 0 1
  exact hc (Fin 3) [.copy 0 1] rfl hf (copy_correct (Fin 3) _ rfl hf)

end CSLibExtTest.ComputerScience.UninterpretedPrograms
