/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.TorusCollapse.MomentumBound

/-! # A zero-action minimizing chain has zero momentum at every step -/

namespace MathlibExt.Geometry.TorusCollapse

example {G : SmoothMetric ℝ} {X : ℕ → ℝ} {n : ℕ} {x y B : ℝ} (h : G.Bounds B)
    (hm : G.Minimizes X n x y) (hz : G.action X n = 0) (i : ℕ) (hi : i < n) :
    G.momentum X n i = 0 := by
  have hp := SmoothMetric.momentum_bound h hm (A := 0) (by simp [hz]) i hi
  simpa using hp

end MathlibExt.Geometry.TorusCollapse
