/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.TorusCollapse.EnergySupport

/-! # The support derivative for a constant endpoint path -/

namespace MathlibExt.Geometry.TorusCollapse.SmoothMetric

example {G : SmoothMetric ℝ} {B x y r : ℝ} {X : ℝ → ℝ} (h : G.Bounds B) (hk : G.LowerBound)
    (hx : G.Segment X x y) (hd : G.distance x y ≤ 2 * r) :
    ∃ e : ℝ → ℝ, e 0 = G.distance x y ^ 2 ∧ deriv e 0 = 0 := by
  obtain ⟨e, _, _, he, he', _⟩ := energy_support (Y := fun _ => y) (l := 0) h hk hx
    contDiff_const (by simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ))
    (by simp [sq]) (by simpa using sq_nonneg r) hd
  exact ⟨e, he, by simpa using he'⟩

end MathlibExt.Geometry.TorusCollapse.SmoothMetric
