/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Distributions.HomogeneousGamma

/-! # Tests of gamma shapes and rates in Euclidean coordinates -/

open MeasureTheory ProbabilityTheory

-- A translated one-dimensional Laplace density at scale 3.
example (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : μ = volume.withDensity fun x => ENNReal.ofReal (1 / 6 * Real.exp (-|x - 2| / 3))) :
    HasLaw (fun x => |x - 2|) (gammaMeasure 1 (1 / 3)) μ := by
  have h' := hasLaw_pow_of_homogeneous_exp_density (ν := volume) (μ := μ)
    (by simp : 0 < Module.finrank ℝ ℝ) (i := 1) one_pos (σ := 3) (by norm_num)
    (c := 1 / 6) (by norm_num) abs 2 (by fun_prop)
    (fun a ha x => by simp [abs_mul, abs_of_nonneg ha]) (by simpa using h)
  simpa [one_div] using h'

-- The square of the ordinary Euclidean radius in dimension 3 at scale 2 has rate 1/8.
example (μ : Measure (EuclideanSpace ℝ (Fin 3))) [IsProbabilityMeasure μ]
    {c : ℝ} (hc : 0 < c)
    (h : μ = volume.withDensity fun x => ENNReal.ofReal (c * Real.exp (-(‖x‖ ^ 2) / 8))) :
    HasLaw (fun x => ‖x‖ ^ 2) (gammaMeasure (3 / 2) (1 / 8)) μ := by
  have h' := hasLaw_euclidean_norm_pow_of_exp_density (e := 3) (i := 2) (by decide)
    (by decide) (σ := 2) two_pos hc 0 (μ := μ) (by norm_num; exact h)
  norm_num at h' ⊢
  exact h'
