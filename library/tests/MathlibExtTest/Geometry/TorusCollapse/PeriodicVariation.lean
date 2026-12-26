/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.TorusCollapse.PeriodicVariation

/-! # Boundary sign and second derivative for a moving endpoint on the real line -/

namespace MathlibExt.Geometry.TorusCollapse

private noncomputable def line : SmoothMetric ℝ where
  g _ := ContinuousLinearMap.mul ℝ ℝ
  gamma _ := 0
  smooth := contDiff_const
  smooth_gamma := contDiff_const
  symm _ u v := mul_comm u v
  pos _ v hv := mul_self_pos.mpr hv
  torsion _ _ _ := rfl
  compatible := by simp

private noncomputable def path (p : ℝ × ℝ) := 1 - p.2 + p.1 * p.2

private theorem smooth : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) path := by
  unfold path
  fun_prop

private theorem velocity : partialD (0, 1) path = fun p => p.1 - 1 := by
  funext ⟨s, t⟩
  rw [← (hasDerivAt_right smooth s t).deriv]
  have h := ((hasDerivAt_id' t).const_sub 1).add ((hasDerivAt_id' t).const_mul s)
  unfold path
  exact h.deriv.trans (by dsimp; ring)

private theorem field : partialD (1, 0) path = fun p => p.2 := by
  funext ⟨s, t⟩
  rw [← (hasDerivAt_left smooth s t).deriv]
  unfold path
  rw [(((hasDerivAt_id' s).mul_const t).const_add (1 - t)).deriv, one_mul]

private theorem geodesic (t : ℝ) (_ht : t ∈ Set.Icc (0 : ℝ) 1) :
    line.cov path (0, 1) (partialD (0, 1) path) (0, t) = 0 := by
  rw [velocity]
  have h := hasDerivAt_right (X := fun p => p.1 - 1) (by fun_prop) 0 t
  simp [SmoothMetric.cov, line, ← h.deriv]

example : deriv (line.energy path) 0 = -2 := by
  rw [line.first_variation smooth geodesic, velocity, field]
  norm_num [SmoothMetric.pair, line]

example : deriv (deriv (line.energy path)) 0 = 2 := by
  rw [line.second_variation smooth geodesic]
  unfold SmoothMetric.indexDensity SmoothMetric.pair
  rw [velocity, field]
  have h (t : ℝ) := (hasDerivAt_right (X := fun p => p.2) (by fun_prop) 0 t).deriv
  have k (t : ℝ) := (hasDerivAt_left (X := fun p => p.2) (by fun_prop) 0 t).deriv
  simp [SmoothMetric.cov, line, SmoothMetric.curvature, ← h, ← k]

end MathlibExt.Geometry.TorusCollapse
