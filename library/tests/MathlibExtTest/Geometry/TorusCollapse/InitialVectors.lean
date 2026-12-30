/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.TorusCollapse.InitialVectors

/-! # Three points in the closed ball at the threshold radius -/

namespace MathlibExt.Geometry.TorusCollapse.SmoothMetric

example {G : SmoothMetric ℝ} {B o x y z : ℝ} (h : G.Bounds B) (hk : G.LowerBound)
    (hx : G.distance o x ≤ 1 / 100) (hy : G.distance o y ≤ 1 / 100)
    (hz : G.distance o z ≤ 1 / 100) (hxy : 1 / 50 ≤ G.distance x y)
    (hyz : 1 / 50 ≤ G.distance y z) : G.distance z x < 1 / 50 := by
  by_contra! h'
  exact no_triple h hk (r := 1 / 100) (by norm_num) le_rfl (o := o) (x := x)
    (y := y) (z := z) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)

end MathlibExt.Geometry.TorusCollapse.SmoothMetric
