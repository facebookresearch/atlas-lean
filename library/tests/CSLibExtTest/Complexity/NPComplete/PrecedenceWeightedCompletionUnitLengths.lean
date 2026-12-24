/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PrecedenceWeightedCompletionUnitLengths

/-!
# Tests for precedence scheduling with unit lengths
-/

namespace MetaMathlibExt.Complexity.NPComplete.PrecedenceWeightedCompletionUnitLengths

open Cslib.CookLevin Cslib.Logic.LegacyPL PrecedenceWeightedCompletion

private def satisfiableFormula : CNF :=
  [[(0, true), (1, true)], [(0, false), (1, true)]]

private def contradictoryFormula : CNF := [[(0, true)], [(0, false)]]

private theorem accepts_satisfiable : satDec (encodeCNF satisfiableFormula) = true := by
  apply ite_eq_left
  change IsSATEncoded _
  refine ⟨satisfiableFormula, rfl, fun _ => true, ?_⟩
  intro c hc
  simp only [satisfiableFormula, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> exact ⟨1, true, by simp, rfl⟩

private theorem rejects_contradictory : satDec (encodeCNF contradictoryFormula) = false := by
  apply ite_eq_right
  change ¬ IsSATEncoded _
  rintro ⟨φ, hφ, v, hv⟩
  obtain rfl := encodeCNF_injective hφ
  obtain ⟨x, b, h₁, eq₁⟩ := hv [(0, true)] (by simp [contradictoryFormula])
  obtain ⟨y, d, h₂, eq₂⟩ := hv [(0, false)] (by simp [contradictoryFormula])
  simp only [List.mem_singleton, Prod.mk.injEq] at h₁ h₂
  rw [h₁.1, h₁.2] at eq₁
  rw [h₂.1, h₂.2] at eq₂
  cases eq₁.symm.trans eq₂

private theorem rejects_empty : satDec [] = false := by
  apply ite_eq_right
  change ¬ IsSATEncoded _
  rintro ⟨φ, h, _⟩
  have h' := congrArg decodeCNF h
  rw [decodeCNF_encodeCNF] at h'
  cases h'

example : ∃ reduce : List Bool → List Bool, Cslib.Complexity.IsPolyTime reduce ∧
    precedenceWeightedCompletionUnitLengthsDec (reduce (encodeCNF satisfiableFormula)) = true ∧
    precedenceWeightedCompletionUnitLengthsDec (reduce (encodeCNF contradictoryFormula)) = false ∧
    precedenceWeightedCompletionUnitLengthsDec (reduce []) = false := by
  obtain ⟨reduce, hpoly, hcorrect⟩ := satDec_polyManyOneRed_precedenceWeightedCompletionUnitLengths
  exact ⟨reduce, hpoly, (hcorrect _).symm.trans accepts_satisfiable,
    (hcorrect _).symm.trans rejects_contradictory, (hcorrect _).symm.trans rejects_empty⟩

private def twoJobs (bound : ℕ) : PrecedenceWeightedCompletionInstance :=
  ([(1, 2), (1, 5)], [(0, 1)], bound)

example : WeightedCompletion (twoJobs 12).1 [0, 1] = 12 := rfl

example : PrecedenceWeightedCompletionFeasible (twoJobs 12) :=
  ⟨[0, 1], List.Perm.refl _, by simp [twoJobs], by decide⟩

end MetaMathlibExt.Complexity.NPComplete.PrecedenceWeightedCompletionUnitLengths
