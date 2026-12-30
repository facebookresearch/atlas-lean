/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Payments
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # An oversized payment at a report of probability zero -/

open Domains.Economics.ScreeningMoralHazard MeasureTheory Payments

private noncomputable def model : Model Bool Unit 2 where
  output := ![0, 1]
  output_strictMono := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  prob _ _ _ := 1 / 2
  prob_nonneg _ _ _ := by norm_num
  sum_prob _ _ := by norm_num [Fin.sum_univ_two]
  cost _ _ := 0
  continuous_prob _ _ := continuous_const
  continuous_cost _ := continuous_const
  exists_cost_nonpos _ := ⟨(), le_rfl⟩

-- Both reports yield expected wages of 5/2. Only the report `true` has a payment above 4.
private noncomputable def menu : Mechanism model where
  contract θ := if θ then ![0, 5] else fun _ => 5 / 2
  effort _ := ()
  limitedLiability θ i := by cases θ <;> fin_cases i <;> norm_num
  incentiveCompatible θ θ' _ := by
    cases θ <;> cases θ' <;> norm_num [Model.agentPayoff, model, Fin.sum_univ_two]

private lemma high : spread model / (1 / 2) ^ 2 < menu.contract true 1 := by
  norm_num [spread, model, menu, Fin.last]

-- Even the other type earns the principal less than the lowest output.
example : profit menu false < model.output 0 ∧
    ∀ e, model.output 0 ≤ model.principalPayoff false e 0 :=
  pointwise menu (by norm_num : (0 : ℝ) < 1 / 2) (fun _ _ _ => le_rfl) true 1 high false

-- The entire probability mass is on the type whose own contract pays less than the cap.
example : (∫ θ, profit menu θ ∂Measure.dirac false) <
    (∫ θ, profit (free model (fun _ => ()) (fun _ _ => le_rfl)) θ ∂Measure.dirac false) ∧
    ¬optimal (Measure.dirac false) menu := by
  have h := result model (Measure.dirac false) continuous_const (fun _ => continuous_const)
    (1 / 2) (by norm_num) (fun _ _ _ => le_rfl)
  exact (h.2 (fun _ => ()) (fun _ _ => le_rfl) (fun _ => measurable_const)).2.1
    menu (integrable_dirac eNorm_lt_top) true 1 high

-- For one output the threshold is zero. At equality the pointwise comparison need not be strict.
example {Θ E : Type*} [MetricSpace E] (M : Model Θ E 1) (θ : Θ) (e : E) :
    spread M = 0 ∧ M.principalPayoff θ e 0 = M.output 0 := by
  have hp : M.prob θ e 0 = 1 := by simpa only [Fin.sum_univ_one] using M.sum_prob θ e
  constructor
  · exact sub_self _
  · simp [Model.principalPayoff, hp]
