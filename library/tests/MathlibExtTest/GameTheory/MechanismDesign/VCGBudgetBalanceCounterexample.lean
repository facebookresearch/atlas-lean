/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.VCGBudgetBalanceCounterexample
import MathlibExt.GameTheory.MechanismDesign.ClarkePivotTwoOutcomes
import Mathlib.Tactic.NormNum

open MathlibExt.GameTheory.MechanismDesign.VCG

private def projectReports (x y : ℝ) : Fin 2 → Bool → ℝ :=
  fun i a => if a then (if i = 0 then x else y) else 0

-- Compute the choice from the two reports directly, not from the counterexample theorem.
private noncomputable def chooseProject (v : Fin 2 → Bool → ℝ) : Bool :=
  if v 0 false + v 1 false < v 0 true + v 1 true then true else false

private theorem second_ne_first : (1 : Fin 2) ≠ 0 := by decide

private theorem chooseProject_efficient (v : Fin 2 → Bool → ℝ) (a : Bool) :
    welfare v a ≤ welfare v (chooseProject v) := by
  simp only [welfare_fin_two, chooseProject]
  split_ifs with h <;> cases a
  · exact h.le
  · exact le_rfl
  · exact le_rfl
  · exact le_of_not_gt h

example : IsIncentiveCompatible chooseProject (grovesPayment chooseProject clarkePivot) :=
  isIncentiveCompatible_clarke chooseProject_efficient

private theorem no_build_welfare : welfare (projectReports 2 (-1)) false = 0 := by
  norm_num [welfare_fin_two, projectReports]

private theorem build_welfare : welfare (projectReports 2 (-1)) true = 1 := by
  norm_num [welfare_fin_two, projectReports, second_ne_first]

private theorem chooses_build : chooseProject (projectReports 2 (-1)) = true := by
  norm_num [chooseProject, projectReports, second_ne_first]

-- The no-build branch is exercised at both strictly lower and equal build welfare.
private theorem chooses_no_build : chooseProject (projectReports (-2) 1) = false := by
  norm_num [chooseProject, projectReports, second_ne_first]

example : chooseProject (projectReports 2 (-2)) = false := by
  norm_num [chooseProject, projectReports, second_ne_first]

-- When the project is rejected at reports (-2, 1), agent 0 costs agent 1 a value of 1.
example : grovesPayment chooseProject clarkePivot (projectReports (-2) 1) 0 = 1 := by
  norm_num [grovesPayment_clarke_bool, chooses_no_build, welfare_fin_two, projectReports,
    second_ne_first, max_def]

local notation "pivotPayment" => grovesPayment chooseProject clarkePivot (projectReports 2 (-1))

-- The externalities are 0 - (-1) for the first agent and 2 - 2 for the second.
private theorem first_payment : pivotPayment 0 = 1 := by
  norm_num [grovesPayment_clarke_bool, chooses_build, no_build_welfare, build_welfare,
    projectReports, max_def]

private theorem second_payment : pivotPayment 1 = 0 := by
  norm_num [grovesPayment_clarke_bool, chooses_build, no_build_welfare, build_welfare,
    projectReports, second_ne_first, max_def]

example : (∑ i, pivotPayment i) = 1 := by
  rw [Fin.sum_univ_two, first_payment, second_payment, add_zero]

-- Both comparisons use the first agent's value for the shared decision.
example :
    let value := projectReports 2 (-1) 0 (chooseProject (projectReports 2 (-1)))
    value - pivotPayment 0 = 1 ∧ value - pivotPayment 1 = 2 ∧
      value - pivotPayment 0 < value - pivotPayment 1 := by
  norm_num [chooses_build, projectReports, first_payment, second_payment]

-- A client extracts a truthful mechanism with a nonzero sum of payments.
example : ∃ f : (Fin 2 → Bool → ℝ) → Bool,
    IsIncentiveCompatible f (grovesPayment f clarkePivot) ∧
      (∑ i, grovesPayment f clarkePivot (projectReports 2 (-1)) i) ≠ 0 := by
  obtain ⟨f, -, hdsic, -, -, -, -, -, htotal, -⟩ := exists_clarke_public_project_counterexample
  have hsum : (∑ i, grovesPayment f clarkePivot (projectReports 2 (-1)) i) = 1 := htotal
  exact ⟨f, hdsic, hsum.trans_ne one_ne_zero⟩
