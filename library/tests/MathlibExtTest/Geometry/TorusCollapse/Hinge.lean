/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.TorusCollapse.Hinge

/-! # Two segments with coincident initial velocity -/

namespace MathlibExt.Geometry.TorusCollapse.SmoothMetric

example {G : SmoothMetric ℝ} {X Y : ℝ → ℝ} {o x y B r : ℝ} (h : G.Bounds B)
    (hk : G.LowerBound) (hx : G.Segment X o x) (hy : G.Segment Y o y) (hr : 0 < r)
    (hd : G.distance o x ≤ r) (hl : G.distance o y ≤ r) (he : deriv X 0 = deriv Y 0) :
    G.distance x y ^ 2 ≤ 4 * r ^ 4 := by
  simpa [he, sq] using hinge h hk hx hy hr hd hl

end MathlibExt.Geometry.TorusCollapse.SmoothMetric
