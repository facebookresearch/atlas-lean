/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.TorusCollapse.MinimizingLimit

/-! # A zero velocity in the limit with coincident endpoints and uniform bounds -/

namespace MathlibExt.Geometry.TorusCollapse

example {G : SmoothMetric ℝ} {B : ℝ} (h : G.Bounds B) (x : ℝ) :
    ∃ z : ℝ → ℝ × (ℝ →L[ℝ] ℝ), (z 0).1 = x ∧ (z 1).1 = x ∧
      ∃ t ∈ Set.Icc (0 : ℝ) 1, G.rate (z t) = 0 := by
  obtain ⟨z, a, b, _, t, ht, he⟩ := SmoothMetric.minimizing_limit h x x
  refine ⟨z, a, b, t, ht, ?_⟩
  rw [G.distance_self, zero_pow (by decide : 2 ≠ 0)] at he
  exact Classical.byContradiction fun hn => (G.pos _ _ hn).not_ge he

end MathlibExt.Geometry.TorusCollapse
