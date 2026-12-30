/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.TorusCollapse.PeriodicBounds

/-! # Uniform estimates in dimension zero, with empty unit sphere -/

namespace MathlibExt.Geometry.TorusCollapse.SmoothMetric

example (G : SmoothMetric (EuclideanSpace ℝ (Fin 0))) : ∃ B, G.Bounds B := by
  apply Periodic.bounds
  intro x k
  rw [show x + shift k = x from Subsingleton.elim _ _]

end MathlibExt.Geometry.TorusCollapse.SmoothMetric
