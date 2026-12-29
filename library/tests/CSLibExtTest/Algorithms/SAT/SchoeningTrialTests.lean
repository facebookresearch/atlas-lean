/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.SAT.SchoeningTrial
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Tests for Schöning’s random-walk trial

These checks cover list order, empty inputs and empty clauses, the acceptance check at the
fuel boundary, the exact masses for a clause with repeated literal occurrences, and the success
probability over no variables, which is one for a satisfiable formula and zero for the formula
made of one empty clause.
-/

open Cslib.Logic.LegacyPL Cslib.Logic.LegacyPL.CNF.Schoening
open scoped ENNReal

private def allFalse {n : ℕ} : Fin n → Bool := fun _ ↦ false
private def allTrue {n : ℕ} : Fin n → Bool := fun _ ↦ true

-- Skip a true clause and take the first of two distinct false clauses.
example : firstFalseClause [[(0, false)], [(1, true)], [(0, true)]] (fun _ ↦ false) =
    some [(1, true)] := rfl

example : firstFalseClause [[], [(0, true)]] (fun _ ↦ false) = some [] := rfl

-- The sole assignment on zero variables is accepted for an empty conjunction.
example : trial (n := 0) [] (by simp) = PMF.pure (some allFalse) := by
  rw [trial]
  have h (a : Fin 0 → Bool) : walk [] (by simp) 0 a =
      PMF.pure (some allFalse) := by
    have ha : a = allFalse := funext fun i ↦ i.elim0
    rw [ha, walk.eq_def]
    rfl
  rw [Nat.mul_zero, funext h, PMF.bind_const]

-- On an empty conjunction, each of the four starting assignments is returned with mass 1/4.
example (a : Fin 2 → Bool) : trial [] (by simp) (some a) = (4 : ℝ≥0∞)⁻¹ := by
  classical
  have h (b : Fin 2 → Bool) : walk [] (by simp) (3 * 2) b = PMF.pure (some b) := by
    rw [walk.eq_def]
    rfl
  rw [trial, funext h, PMF.bind_apply, tsum_eq_single a]
  · simp
  · intro b hb
    have hab : some a ≠ some b := fun h ↦ hb (Option.some.inj h).symm
    simp [PMF.pure_apply, hab]

-- An empty clause is not an empty conjunction, including with zero variables.
example : trial (n := 0) [[]] (by simp) = PMF.pure none := by
  rw [trial]
  have h (a : Fin 0 → Bool) : walk [[]] (by simp) 0 a = PMF.pure none := by
    rw [walk]
    rfl
  rw [Nat.mul_zero, funext h, PMF.bind_const]

-- An empty selected clause still fails when there is fuel to flip a variable.
example : walk (n := 2) [[], [(0, true)]] (by simp) 4 allFalse = PMF.pure none := by
  rw [walk]
  rfl

-- Zero fuel permits a check but not a flip.
example : walk (n := 1) [[(0, true)]] (by simp) 0 allFalse = PMF.pure none := by
  rw [walk]
  rfl

example : walk (n := 1) [[(0, true)]] (by simp) 0 allTrue = PMF.pure (some allTrue) := by
  rw [walk]
  rfl

-- A unit clause starting false succeeds with exactly one flip, on the final check.
example : walk (n := 1) [[(0, true)]] (by simp) 1 allFalse = PMF.pure (some allTrue) := by
  rw [walk.eq_def]
  change (PMF.uniformFintype (Fin 1)).bind _ = _
  have h (i : Fin 1) : walk [[(0, true)]] (by simp) 0
      (fun j : Fin 1 ↦ if j = i then !allFalse j else allFalse j) =
        PMF.pure (some allTrue) := by
    have ha : (fun j : Fin 1 ↦ if j = i then !allFalse j else allFalse j) = allTrue := by
      funext j
      simp [Subsingleton.elim j i, allFalse, allTrue]
    rw [ha, walk.eq_def]
    rfl
  calc
    _ = (PMF.uniformFintype (Fin 1)).bind (fun _ ↦ PMF.pure (some allTrue)) := by
      congr 1
      funext i
      exact h _
    _ = _ := PMF.bind_const _ _

private def duplicated : CNF := [[(0, true), (0, true), (1, true)]]
private theorem duplicated_bounded : ∀ c ∈ duplicated, ∀ l ∈ c, l.1 < 2 := by
  simp [duplicated]

private def xOnly : Fin 2 → Bool := fun i ↦ if i = 0 then true else false
private def yOnly : Fin 2 → Bool := fun i ↦ if i = 1 then true else false

private theorem duplicated_walk : walk duplicated duplicated_bounded 1 allFalse =
    (PMF.uniformFintype (Fin 3)).bind fun i ↦ PMF.pure (some (if i.val < 2 then xOnly else yOnly)) := by
  rw [walk.eq_def]
  change (PMF.uniformFintype (Fin 3)).bind _ = _
  congr 1
  funext i
  fin_cases i <;> rw [walk.eq_def] <;> rfl

-- From all-false, one flip gives x-only with two indices and y-only with one index.
-- In particular, sampling distinct literals instead would give different masses.
example : walk duplicated duplicated_bounded 1 allFalse (some xOnly) =
    (3 : ℝ≥0∞)⁻¹ + (3 : ℝ≥0∞)⁻¹ := by
  classical
  have hxy : some xOnly ≠ some yOnly := fun h ↦
    Bool.noConfusion (congrFun (Option.some.inj h) 0)
  rw [duplicated_walk, PMF.bind_apply, tsum_fintype, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_one]
  simp [PMF.pure_apply, hxy]

example : walk duplicated duplicated_bounded 1 allFalse (some yOnly) =
    (3 : ℝ≥0∞)⁻¹ := by
  classical
  have hyx : some yOnly ≠ some xOnly := fun h ↦
    Bool.noConfusion (congrFun (Option.some.inj h) 0)
  rw [duplicated_walk, PMF.bind_apply, tsum_fintype, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_one]
  simp [PMF.pure_apply, hyx]

-- The empty formula over no variables: the trial returns an assignment with probability one.
example : (trial (n := 0) ([] : CNF) (by simp)).toOuterMeasure {o | o.isSome} = 1 :=
  trial_success_eq_one_of_zero ⟨fun _ ↦ false, by simp⟩ _

-- The formula with one empty clause is unsatisfiable, and over no variables its trial never
-- returns an assignment: the satisfiability hypothesis above cannot be dropped.
example : (trial (n := 0) ([[]] : CNF) (by simp)).toOuterMeasure {o | o.isSome} = 0 := by
  rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
  intro o ho hsome
  obtain ⟨a, rfl⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨v, hv⟩ := cnfSat_of_mem_trial_support _ ho
  obtain ⟨x, b, hx, -⟩ := hv [] (by simp)
  simp at hx
