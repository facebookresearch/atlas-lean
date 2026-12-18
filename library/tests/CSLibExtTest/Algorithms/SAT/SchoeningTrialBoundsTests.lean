/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.SAT.SchoeningTrialBounds

/-!
# Tests for the bounds around one Schöning trial

These checks apply the zero-variable success lemma to the empty formula, show on the formula
made of one empty clause that its satisfiability hypothesis cannot be dropped, and evaluate the
comparison of the explicit bound with the two-thirds bound, including a case with `1 ≤ n`
dropped where the comparison fails.
-/

open Cslib.Logic.LegacyPL Cslib.Logic.LegacyPL.CNF.Schoening

-- The empty formula over no variables: the trial returns an assignment with probability one.
example : (trial (n := 0) ([] : CNF) (by simp)).toOuterMeasure {o | o.isSome} = 1 :=
  trial_success_eq_one_of_zero ⟨fun _ ↦ false, by simp⟩ _

-- The formula with one empty clause is unsatisfiable, and over no variables its trial never
-- returns an assignment.
example : (trial (n := 0) ([[]] : CNF) (by simp)).toOuterMeasure {o | o.isSome} = 0 := by
  rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
  intro o ho hsome
  obtain ⟨a, rfl⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨v, hv⟩ := cnfSat_of_mem_trial_support _ ho
  obtain ⟨x, b, hx, -⟩ := hv [] (by simp)
  simp at hx

-- With k = 4, n = 3 and m = 1: (1/10) (2/3)^3 (3/4) ≤ (2/3) (2/3).
example : 1 / (3 * ((3 : ℕ) : ℝ) + 1) * (((4 : ℕ) : ℝ) / (2 * (((4 : ℕ) : ℝ) - 1))) ^ 3 *
    ((((4 : ℕ) : ℝ) - 1) / ((4 : ℕ) : ℝ)) ^ (4 - 3) ≤
      2 / 3 * (((4 : ℕ) : ℝ) / (2 * (((4 : ℕ) : ℝ) - 1))) ^ 1 :=
  success_bound_le_two_thirds_mul_pow (by norm_num) (by norm_num) (by norm_num)

-- Without 1 ≤ n the comparison can fail: with k = 3 and n = m = 0 the left side is 1.
example : ¬ 1 / (3 * ((0 : ℕ) : ℝ) + 1) * (((3 : ℕ) : ℝ) / (2 * (((3 : ℕ) : ℝ) - 1))) ^ 0 *
    ((((3 : ℕ) : ℝ) - 1) / ((3 : ℕ) : ℝ)) ^ (3 - 3) ≤
      2 / 3 * (((3 : ℕ) : ℝ) / (2 * (((3 : ℕ) : ℝ) - 1))) ^ 0 := by
  norm_num
