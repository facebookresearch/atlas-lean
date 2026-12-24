/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.GaussianMeanHalfspaceProjection

open ProbabilityTheory MeasureTheory

-- The variance-one normal of mean two attains divergence two from the standard normal.
example : InformationTheory.klDiv (gaussianReal 2 1) (gaussianReal 0 1) = 2 := by
  have hi : Integrable (fun x : ℝ => x) (gaussianReal 2 1) :=
    (memLp_id_gaussianReal (μ := 2) (v := 1) 1).integrable (by norm_num)
  have h := (InformationTheory.gaussian_mean_halfspace_projection (gaussianReal 2 1) hi).2.1
  rw [integral_id_gaussianReal] at h
  have v := h.mpr rfl
  norm_num at v ⊢
  exact v
