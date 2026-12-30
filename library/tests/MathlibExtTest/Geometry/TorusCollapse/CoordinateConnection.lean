/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.TorusCollapse.CoordinateConnection

/-! # Curvature and commutation for the ordinary metric on the real line -/

namespace MathlibExt.Geometry.TorusCollapse

private noncomputable def flat : SmoothMetric ℝ where
  g _ := ContinuousLinearMap.mul ℝ ℝ
  gamma _ := 0
  smooth := contDiff_const
  smooth_gamma := contDiff_const
  symm _ u v := mul_comm u v
  pos _ v hv := mul_self_pos.mpr hv
  torsion _ _ _ := rfl
  compatible := by simp

example (x u v w : ℝ) : flat.curvature x u v w = 0 := by
  simp [SmoothMetric.curvature, flat]

example (u v z : ℝ) :
    flat.cov id u (flat.cov id v id) z = flat.cov id v (flat.cov id u id) z := by
  apply sub_eq_zero.mp
  rw [flat.commutator contDiff_id contDiff_id]
  simp [SmoothMetric.curvature, flat]

end MathlibExt.Geometry.TorusCollapse
