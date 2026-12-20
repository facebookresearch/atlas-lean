/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Process.SpaceTimeWhiteNoise
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! # Set evaluations of space-time white noise -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsComplete P] [ℱ.IsRightContinuous]
  {ξ : SpaceTimeRegion → Ω → ℝ}

-- The set evaluations are jointly Gaussian, not just individually Gaussian.
example (h : IsSpaceTimeWhiteNoise ξ ℱ P) : IsGaussianProcess ξ P := by
  obtain ⟨W, hW, -, hξ⟩ := h.1
  exact (hW.comp_right SpaceTimeRegion.indicator).congr fun A ↦ (hξ A).symm

example (h : IsSpaceTimeWhiteNoise ξ ℱ P) (A : SpaceTimeRegion) : ∫ ω, ξ A ω ∂P = 0 := by
  obtain ⟨W, -, hW, hξ⟩ := h.1
  exact (integral_congr_ae (hξ A)).trans (hW _)

-- Check the normalization of the covariance for arbitrary overlapping regions.
private lemma region_covariance (h : IsSpaceTimeWhiteNoise ξ ℱ P) (A B : SpaceTimeRegion) :
    ∫ ω, ξ A ω * ξ B ω ∂P = volume.real (A.val ∩ B.val) := by
  obtain ⟨W, -, -, hξ⟩ := h.1
  calc
    _ = ⟪W A.indicator, W B.indicator⟫ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hξ A, hξ B] with ω ha hb
      rw [Real.inner_apply, ha, hb]
    _ = _ := by
      rw [W.inner_map_map, SpaceTimeRegion.indicator, SpaceTimeRegion.indicator,
        L2.real_inner_indicatorConstLp_one_indicatorConstLp_one _ _ _ _, measureReal_def,
        Measure.restrict_apply (A.property.1.inter B.property.1),
        inter_eq_self_of_subset_left (inter_subset_left.trans A.property.2.1)]
      rfl

-- The unit square has unit variance, so the identically zero field cannot qualify.
example : ¬ IsSpaceTimeWhiteNoise (fun _ _ ↦ 0) ℱ P := by
  intro h
  let A := SpaceTimeRegion.rectangle (Icc 0 1) measurableSet_Icc (by simp) 1
  have hA := region_covariance h A A
  rw [inter_self] at hA
  simp only [A, SpaceTimeRegion.rectangle, measureReal_def, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Icc] at hA
  simp at hA

-- The closed right endpoint belongs to the past.
example (h : IsSpaceTimeWhiteNoise ξ ℱ P) (s : Set ℝ) (hs : MeasurableSet s)
    (hfin : volume s ≠ ∞) (t : ℝ≥0) : Measurable[ℱ t] (ξ (.rectangle s hs hfin t)) :=
  h.2.1 t _ (prod_mono Icc_subset_Iic_self (subset_univ _))

-- Only the strict future is used in the independence condition.
example (h : IsSpaceTimeWhiteNoise ξ ℱ P) (t : ℝ≥0) (A : SpaceTimeRegion)
    (hA : ∀ z ∈ A.val, (t : ℝ) < z.1) :
    Indep (MeasurableSpace.comap (ξ A) inferInstance) (ℱ t) P :=
  h.2.2.1 t A fun z hz ↦ ⟨hA z hz, mem_univ _⟩
