/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.AdditiveBuyer
import MathlibExt.GameTheory.MechanismDesign.IndependentGoodsRevenue

/-! # Tests for product-law revenue and unrestricted lottery menus -/

open MeasureTheory
open scoped NNReal ENNReal
open MathlibExt.GameTheory.MechanismDesign
open AdditiveBuyer
open MenuSizeRevenue (Valuation additiveValue bundleValue bundleRevenue)

-- Posting a price for the entire bundle gives a measurable choice, including at ties.
example {ι : Type*} [Fintype ι] (p : ℝ≥0) :
    let a := fun (v : Valuation ι) (_ : ι) => (postedPrice p).alloc (bundleValue v)
    let t := fun v : Valuation ι => (postedPrice p).payment (bundleValue v)
    Measurable a ∧ Measurable t ∧ IsLotteryMenu a t := by
  intro a t
  have hm : Measurable (bundleValue (ι := ι)) :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  refine ⟨Measurable.of_eval (fun _ => (postedPrice p).measurable_alloc.comp hm),
    (postedPrice p).measurable_payment.comp hm, (isLotteryMenu_iff a t).mpr ?_⟩
  have hv (v r : Valuation ι) : additiveValue v (a r) =
      scalarValue (bundleValue v) ((postedPrice p).alloc (bundleValue r)) := by
    simp only [a, additiveValue, scalarValue, bundleValue, NNReal.coe_sum, ← Finset.mul_sum]
    exact mul_comm _ _
  simp only [hv]
  exact ⟨fun v r => (postedPrice p).dsic _ _, fun v => (postedPrice p).ir _⟩

-- A compulsory payment for nothing fails the opt-out condition even at the zero type.
example : ¬ IsLotteryMenu (ι := Unit) (fun _ _ => ⟨0, by simp⟩) (fun _ => 1) := by
  intro h
  have hir := ((isLotteryMenu_iff _ _).mp h).2 0
  simp [additiveValue] at hir
  exact one_pos.not_ge hir

-- The sum of the item suprema specializes to the two-good pricing benchmark.
example (D : Bool → ProbabilityMeasure ℝ≥0) :
    srev D = separateRevenue (D true) (D false) := by
  rw [separateRevenue_eq_add, srev, Fintype.sum_bool]

-- For one good, the grand-bundle benchmark recovers the marginal monopoly revenue.
example (D : Unit → ProbabilityMeasure ℝ≥0) :
    bundleRevenue (Measure.pi fun i => (D i : Measure ℝ≥0)) = monopolyRevenue (D ()) := by
  have h : bundleValue (ι := Unit) = Function.eval () := by
    funext v
    simp [bundleValue, Function.eval]
  rw [bundleRevenue_eq_monopolyRevenue D, h,
    (measurePreserving_eval (fun i => (D i : Measure ℝ≥0)) ()).map_eq]

-- An atom at the price is paid for, rather than discarded.
example (p : ℝ≥0) : postedRevenue (Measure.dirac p) p = p := by
  simp [postedRevenue]

-- The supremum really can fail to be a maximum for a single item.
example : ∃ D : Unit → ProbabilityMeasure ℝ≥0, srev D = 1 ∧
    ¬ ∃ p : ℝ≥0, postedRevenue (D ()) p = srev D := by
  obtain ⟨μ, hμ⟩ := exists_reciprocal_tail
  obtain ⟨hs, hp⟩ := monopolyRevenue_of_reciprocal_tail μ hμ
  refine ⟨fun _ => μ, ?_⟩
  simp only [srev, Fintype.sum_unique, hs, true_and, not_exists]
  exact fun p => (hp p).2.ne
