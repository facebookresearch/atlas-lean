/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Distributions.ThresholdExcessBlockTail
import Mathlib.Probability.Distributions.Uniform

/-! # Two independent draws from three equally likely values -/

open MeasureTheory ProbabilityTheory Set

private noncomputable def threePoint : Measure ℝ := Measure.uniformOfFinset {0, 1, 2}

private instance : IsProbabilityMeasure threePoint := ⟨by
  norm_num [threePoint, Measure.uniformOfFinset_apply, Finset.card_insert_of_notMem,
    ENNReal.div_self (by norm_num : (3 : ENNReal) ≠ 0) (by simp : (3 : ENNReal) ≠ ⊤)]⟩

-- The atom at zero is not a strict crossing. Conditional on crossing zero, the values
-- 1 and 2 are equally likely; only the latter exceeds 1.
example : let μ := Measure.pi (fun _ : Fin 2 ↦ threePoint)
    μ.real {ω | (0 : ℝ) < ⨆ i, ω i} = 8 / 9 ∧ μ.real {ω | (1 : ℝ) < ⨆ i, ω i} = 5 / 9 := by
  intro μ
  have hc : cdf threePoint 0 = 1 / 3 := by
    rw [cdf_eq_real, measureReal_def]
    norm_num [threePoint, Measure.uniformOfFinset_apply, Finset.filter_insert,
      Finset.filter_singleton, Finset.card_insert_of_notMem, ENNReal.toReal_div]
  have hi := iIndepFun_pi (μ := fun _ : Fin 2 ↦ threePoint) (X := fun _ x ↦ x)
    (fun _ ↦ aemeasurable_id)
  have h (y : ℝ) (hy : 0 ≤ y) := measureReal_maximum_gt_eq_of_threshold_excess
    (n := 2) (ν := threePoint) hi
    (fun i ↦ (measurePreserving_eval (fun _ : Fin 2 ↦ threePoint) i).hasLaw)
    (u := 0) (by rw [hc]; norm_num) hy
  constructor
  · have he : (cond threePoint (Ioi 0)).real {z | z - 0 ≤ 0} = 0 := by
      rw [measureReal_def, cond_apply measurableSet_Ioi]
      have hd : Ioi (0 : ℝ) ∩ {z | z - 0 ≤ 0} = ∅ := by ext z; simp
      rw [hd]; simp
    have h0 := h 0 le_rfl
    rw [he, hc] at h0
    norm_num at h0 ⊢
    exact h0
  · have he : (cond threePoint (Ioi 0)).real {z | z - 0 ≤ 1} = 1 / 2 := by
      rw [measureReal_def, cond_apply measurableSet_Ioi, ENNReal.toReal_mul, ENNReal.toReal_inv]
      norm_num [threePoint, Measure.uniformOfFinset_apply, Finset.filter_insert,
        Finset.filter_singleton, Finset.card_insert_of_notMem, ENNReal.toReal_div]
    have h1 := h 1 zero_le_one
    rw [he, hc] at h1
    norm_num at h1 ⊢
    exact h1
