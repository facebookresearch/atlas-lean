/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.StieltjesInversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-! # Tests for Stieltjes inversion, including an atom on the boundary -/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology

namespace MathlibExtTest.Probability.StieltjesInversion

private noncomputable abbrev twoAtoms : Measure ℝ := Measure.dirac 0 + Measure.dirac 3

-- A measure of total mass two: only the first atom lies in (-1,1).
example : Tendsto (fun e : ℝ ↦ (π : ℂ)⁻¹ * ∫ t : ℝ in Ioo (-1) 1,
    (resolventTransform twoAtoms ((t : ℂ) + e * Complex.I) -
      resolventTransform twoAtoms ((t : ℂ) - e * Complex.I)) / (2 * Complex.I))
    (𝓝[>] 0) (𝓝 1) := by
  have h := (stieltjes_inversion_Ioo twoAtoms (by norm_num : (-1 : ℝ) < 1)
    (by norm_num [add_apply, Measure.dirac_apply' _ (measurableSet_singleton _)])
    (by norm_num [add_apply, Measure.dirac_apply' _ (measurableSet_singleton _)])).2
  have hm : twoAtoms.real (Ioo (-1) 1) = 1 := by
    norm_num [measureReal_def, twoAtoms, add_apply, Measure.dirac_apply' _ measurableSet_Ioo]
  simpa only [hm, Complex.ofReal_one] using h

private lemma cauchy_half : (cauchyMeasure 0 1).real (Ioi 0) = 1 / 2 := by
  rw [← integral_indicator_one measurableSet_Ioi, cauchyMeasure_of_scale_ne_zero 0 one_ne_zero,
    integral_withDensity_eq_integral_toReal_smul (measurable_cauchyPDF 0 1)
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  calc
    _ = ∫ t : ℝ in Ioi 0, π⁻¹ * (1 + t ^ 2)⁻¹ := by
      rw [← integral_indicator measurableSet_Ioi]; apply integral_congr_ae; filter_upwards with t
      by_cases ht : 0 < t <;>
        simp [ht, cauchyPDF_def, cauchyPDFReal_def', smul_eq_mul]; positivity
    _ = _ := by rw [integral_const_mul, integral_Ioi_inv_one_add_sq]; simp; field_simp

-- Unbounded continuity set for a measure with Cauchy tails: no moment bound is assumed.
example : Tendsto (fun e : ℝ ↦ π⁻¹ * ∫ t : ℝ in Ioi 0,
    (resolventTransform (cauchyMeasure 0 1) ((t : ℂ) + e * Complex.I)).im)
    (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have hnull : cauchyMeasure 0 1 (frontier (Ioi 0)) = 0 := by
    rw [frontier_Ioi, cauchyMeasure_of_scale_ne_zero 0 one_ne_zero]
    exact withDensity_absolutelyContinuous _ _ (measure_singleton _)
  simpa only [cauchy_half] using (stieltjes_inversion _ measurableSet_Ioi hnull).1

-- The boundary condition matters: for a point mass at the endpoint every smoothed integral
-- is one half even though the original open half-line has mass zero.
example {e : ℝ} (he : 0 < e) :
    π⁻¹ * (∫ t : ℝ in Ioi 0,
      (resolventTransform (Measure.dirac (0 : ℝ)) ((t : ℂ) + e * Complex.I)).im) = 1 / 2 ∧
    (Measure.dirac (0 : ℝ)).real (Ioi 0) = 0 := by
  refine ⟨?_, by simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Ioi]⟩
  rw [(resolventTransform_cauchy_smoothing (Measure.dirac 0) he (Ioi 0) measurableSet_Ioi).2,
    measureReal_def, Measure.map_apply (by fun_prop) measurableSet_Ioi,
    Measure.prod_apply (by measurability), lintegral_dirac]
  have hs : Prod.mk (0 : ℝ) ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 + e * p.2) ⁻¹' Ioi 0) = Ioi 0 := by
    ext y; simp [he]
  rw [hs]; exact cauchy_half

end MathlibExtTest.Probability.StieltjesInversion
