/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.TorusCollapse.ChainMinimum

/-! # Existence of a two-edge minimizer on the line under uniform metric bounds -/

namespace MathlibExt.Geometry.TorusCollapse

example (G : SmoothMetric ℝ) (B x y : ℝ) (h : G.Bounds B) :
    ∃ z, ∀ w, G.sq x (z - x) + G.sq z (y - z) ≤ G.sq x (w - x) + G.sq w (y - w) := by
  let X := fun w : ℝ => fun i : ℕ => if i = 0 then x else if i = 1 then w else y
  obtain ⟨Y, hY⟩ := SmoothMetric.exists_minimum (n := 2) (x := x) (y := y) h (X x) rfl rfl
  refine ⟨Y 1, fun w => ?_⟩
  simpa [SmoothMetric.action, Finset.sum_range_succ, hY.start, hY.finish, X] using
    hY.least (X w) rfl rfl

end MathlibExt.Geometry.TorusCollapse
