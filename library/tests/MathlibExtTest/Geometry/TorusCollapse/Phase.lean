/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.TorusCollapse.Phase

/-! # Recovering the velocity of the first edge in a two-step partition -/

namespace MathlibExt.Geometry.TorusCollapse

example (G : SmoothMetric ℝ) (X : ℕ → ℝ) :
    G.rate (G.state X 2 0) = 2 * (X 1 - X 0) := by
  simp [G.rate_state, SmoothMetric.velocity]

end MathlibExt.Geometry.TorusCollapse
