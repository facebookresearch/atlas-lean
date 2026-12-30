/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.TorusCollapse.MetricSegment

/-! # Uniform bounds imply separation of points -/

namespace MathlibExt.Geometry.TorusCollapse

example (G : SmoothMetric ℝ) (B x y : ℝ) (h : G.Bounds B) (he : G.distance x y = 0) : x = y := by
  have := h.ambient x y
  simpa [he] using this

end MathlibExt.Geometry.TorusCollapse
