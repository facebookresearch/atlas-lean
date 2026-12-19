/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.GaussianUnitVarianceCylinder

/-!
# Tests for Gaussian directional variance rigidity

The Gaussian restricted to the closed unit interval cannot have unit variance, whereas the
unrestricted Gaussian does.
-/

open MeasureTheory ProbabilityTheory Set
open MathlibExt.Probability.GaussianUnitVarianceCylinderAIMConvexGeometryProblem23Wanted

private abbrev Line := EuclideanSpace ℝ (Fin 1)
private noncomputable def e : Line := EuclideanSpace.single 0 1

private lemma unit_e : ‖e‖ = 1 := by simp [e]

example : variance (fun x : Line => inner ℝ x e)
    (stdGaussian Line)[|Metric.closedBall 0 1] ≠ 1 := by
  intro hvar
  by_cases hz : stdGaussian Line (Metric.closedBall 0 1) = 0
  · simp [cond_eq_zero_of_meas_eq_zero hz] at hvar
  · have h := unitDirectionalVarianceImpliesCylinder_holds 1 (Metric.closedBall 0 1) e
      Metric.isClosed_closedBall (convex_closedBall _ _) (pos_iff_ne_zero.mpr hz) unit_e
      hvar 0 (Metric.mem_closedBall_self zero_le_one) 2
    norm_num [Metric.mem_closedBall, dist_zero_right, norm_smul, unit_e] at h

example : variance (fun x : Line => inner ℝ x e) (stdGaussian Line)[|Set.univ] = 1 := by
  rw [cond_univ]
  have hf : (fun x : Line => inner ℝ x e) = (innerSL ℝ e : Line →L[ℝ] ℝ) :=
    funext fun x => real_inner_comm e x
  rw [hf, variance_dual_stdGaussian, innerSL_apply_norm, unit_e, one_pow]
