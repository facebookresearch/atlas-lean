/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.TorusCollapse.DiscreteEnergy

/-! # A single edge and a constant chain -/

namespace MathlibExt.Geometry.TorusCollapse

example (G : SmoothMetric ℝ) (X : ℕ → ℝ) : G.action X 1 = G.sq (X 0) (X 1 - X 0) := by
  simp [SmoothMetric.action]

example (G : SmoothMetric ℝ) (x : ℝ) (n : ℕ) : G.action (fun _ => x) n = 0 := by
  simp [SmoothMetric.action, SmoothMetric.sq]

end MathlibExt.Geometry.TorusCollapse
