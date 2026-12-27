/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.OperationsResearch.Inventory.SetupCostInventory
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Domains.OperationsResearch.Inventory

open Filter MeasureTheory Set

-- Check the examples using the public equations and the certificate fields, not reduction.
attribute [local irreducible] adjustedActionCost adjustedValue expectedCost orderUpTo periodCost
  postOrderCost value

/-- Deterministic unit demand, replenished before the demand arrives. -/
private noncomputable abbrev unitDemand : Measure ℝ := Measure.dirac 1

private lemma unitDemand_bounded : ∀ᵐ w ∂unitDemand, |w| ≤ (1 : ℝ) := by
  rw [unitDemand, ae_dirac_eq]
  simp

/-- The one-period cost with zero continuation, unit cost `1`, backlog rate `3`, and holding
rate `1`. -/
private noncomputable abbrev onePeriodCost : ℝ → ℝ := postOrderCost unitDemand 3 1 1 (fun _ ↦ 0)

private lemma onePeriodCost_left {y : ℝ} (hy : y ≤ 1) : onePeriodCost y = 3 - 2 * y := by
  have hx : y - 1 ≤ 0 := sub_nonpos.mpr hy
  simp only [onePeriodCost, unitDemand, postOrderCost_eq, expectedCost, integral_dirac,
    periodCost_of_nonpos _ _ hx, one_mul, add_zero]
  ring

private lemma onePeriodCost_right {y : ℝ} (hy : 1 ≤ y) : onePeriodCost y = 2 * y - 1 := by
  have hx : 0 ≤ y - 1 := sub_nonneg.mpr hy
  simp only [onePeriodCost, unitDemand, postOrderCost_eq, expectedCost, integral_dirac,
    periodCost_of_nonneg _ _ hx, one_mul, add_zero]
  ring

private lemma onePeriodCost_min (y : ℝ) : onePeriodCost 1 ≤ onePeriodCost y := by
  rw [onePeriodCost_left (y := 1) le_rfl]
  rcases le_total y 1 with hh | hh
  · rw [onePeriodCost_left hh]
    linarith
  · rw [onePeriodCost_right hh]
    linarith

-- The setup cost gives a strict reorder interval and a tie at its first left endpoint.
example : ∃ s, s = 0 ∧ orderUpTo s 1 (-1) = 1 ∧ orderUpTo s 1 2 = 2 ∧
    adjustedActionCost 2 onePeriodCost 0 0 = adjustedActionCost 2 onePeriodCost 0 1 ∧
    value unitDemand 3 1 2 1 (fun _ ↦ 0) 1 (-1) = 4 ∧
    Tendsto onePeriodCost (cocompact ℝ) atTop ∧
    ∀ y, -1 ≤ y → 3 ≤ adjustedActionCost 2 onePeriodCost (-1) y := by
  have h := finiteHorizon_optimalSS (μ := unitDemand) (b := 3) (h := 1) (K := 2) (c := 1)
    (terminal := fun _ ↦ 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    unitDemand_bounded (convexOn_const _ convex_univ) (by intro; norm_num) 0
  simp only [value_zero] at h
  obtain ⟨s, hs⟩ : ∃ s, IsOptimalSS 2 onePeriodCost s 1 := h.2.2.2.2 1 onePeriodCost_min
  have he : onePeriodCost s = 2 + onePeriodCost 1 := hs.reorder_point.1.2
  rw [onePeriodCost_left hs.reorder_point.1.1, onePeriodCost_left (y := 1) le_rfl] at he
  have hs0 : s = 0 := by linarith
  subst s
  have hBelow : orderUpTo 0 1 (-1) = 1 := orderUpTo_of_lt _ (by norm_num)
  have hValue : (3 : ℝ) = adjustedValue 2 onePeriodCost (-1) := by
    have hAtOrder := hs.attains (-1)
    rw [hBelow, adjustedActionCost_of_lt _ _ (by norm_num),
      onePeriodCost_left (y := 1) le_rfl] at hAtOrder
    norm_num at hAtOrder
    exact hAtOrder
  refine ⟨0, rfl, hBelow, orderUpTo_of_le _ (by norm_num), ?_, ?_, h.2.2.1,
    fun y hy ↦ hValue.trans_le (hs.lower_bound (-1) y hy)⟩
  · have hStay := hs.attains 0
    have hOrder := hs.tie (by norm_num)
    rw [orderUpTo_of_le 1 le_rfl] at hStay
    exact hStay.trans hOrder.symm
  · have hStep := value_succ unitDemand 3 1 2 1 (fun _ ↦ 0) 0 (-1)
    rw [value_zero] at hStep
    refine hStep.trans ?_
    change adjustedValue 2 onePeriodCost (-1) - 1 * (-1) = 4
    rw [← hValue]
    norm_num

-- When setup is free, the least minimizer gives a base-stock order at every stock.
example : ∃ S s, IsLeast {x | ∀ y, onePeriodCost x ≤ onePeriodCost y} S ∧ s = S ∧
    ∀ x, orderUpTo s S x = max x S := by
  have h := finiteHorizon_optimalSS (μ := unitDemand) (b := 3) (h := 1) (K := 0) (c := 1)
    (terminal := fun _ ↦ 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    unitDemand_bounded (convexOn_const _ convex_univ) (by intro; norm_num) 0
  simp only [value_zero] at h
  obtain ⟨S, hS⟩ : ∃ S, IsLeast {x | ∀ y, onePeriodCost x ≤ onePeriodCost y} S := h.2.2.2.1
  obtain ⟨s, hs⟩ : ∃ s, IsOptimalSS 0 onePeriodCost s S := h.2.2.2.2 S hS.1
  have e := hs.base_stock rfl hS
  refine ⟨S, s, hS, e, fun x ↦ ?_⟩
  rw [e]
  rcases lt_or_ge x S with hx | hx
  · rw [orderUpTo_of_lt S hx, max_eq_right hx.le]
  · rw [orderUpTo_of_le S hx, max_eq_left hx]

end Domains.OperationsResearch.Inventory
