/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.AutomatedReasoning.Certificates.RupSoundness
import CSLibExt.Logics.Propositional.CNF.RestrictionCons

/-!
# Tests for soundness of RUP clause addition

For $F = \{x_0, \neg x_0 \lor x_1\}$ the clause $x_1$ is RUP. Every model of $F$ then makes $x_1$
true, appending $x_1$ keeps the models and satisfiability, and a model of $F$ checks the
entailment. An unsatisfiable formula with a conflict on the empty clause stays unsatisfiable when
the empty clause is appended.
-/

open Cslib.Algorithms.SAT.UnitPropagation
open Cslib.Logic.LegacyPL

namespace CSLibExtTest.AutomatedReasoning.Certificates.RupSoundness

/-- The formula $\{x_0, \neg x_0 \lor x_1\}$. -/
abbrev F : CNF := [[(0, true)], [(0, false), (1, true)]]

-- The clause x₁ is not a tautology.
theorem notTaut : ¬CNF.Blocked.IsTautology [(1, true)] := by
  rintro ⟨x, _, hx⟩
  simp at hx

-- Propagating x₀ leaves x₁; the negated unit ¬x₁ closes the conflict.
theorem rup : F.IsRUP [(1, true)] := by
  apply CNF.isRUP_iff_upConflict.mpr
  refine .step _ (0, true) (by decide) ?_
  simp
  refine .step _ (1, true) (by decide) (.empty _ ?_)
  simp

-- Every model of F makes x₁ true.
example (assignment : Nat → Bool) (h : F.Satisfies assignment) : assignment 1 = true := by
  obtain ⟨l, hl, hsat⟩ := (CNF.isRUP_sound notTaut rup).1 assignment h
  simp only [List.mem_singleton] at hl
  subst hl
  exact hsat

-- Appending x₁ keeps the satisfying assignments and satisfiability.
example : F.LogicallyEquivalent (F ++ [[(1, true)]]) := (CNF.isRUP_sound notTaut rup).2.1
example : F.SatEquivalent (F ++ [[(1, true)]]) := (CNF.isRUP_sound notTaut rup).2.2

-- The all-true assignment satisfies F, hence the RUP clause and the extended formula.
example : (F ++ [[(1, true)]]).Satisfies fun _ ↦ true :=
  ((CNF.isRUP_sound notTaut rup).2.1 fun _ ↦ true).mp (by simp [F])

-- For x₀ ∧ ¬x₀ the empty clause is RUP, and the formula stays unsatisfiable with it appended.
example : ¬CNFSat ([[(0, true)], [(0, false)]] ++ [[]] : CNF) := by
  have h : CNF.IsRUP [[(0, true)], [(0, false)]] [] := by
    apply CNF.isRUP_iff_upConflict.mpr
    refine .step _ (0, true) (by decide) (.empty _ ?_)
    simp
  intro hsat
  have hnt : ¬CNF.Blocked.IsTautology ([] : CNFClause) := by
    rintro ⟨x, hx, _⟩
    simp at hx
  refine not_cnfSat_of_upConflict (formula := [[(0, true)], [(0, false)]]) ?_
    ((CNF.isRUP_sound hnt h).2.2.mpr hsat)
  exact .step _ (0, true) (by decide) (.empty _ (by simp))

end CSLibExtTest.AutomatedReasoning.Certificates.RupSoundness
