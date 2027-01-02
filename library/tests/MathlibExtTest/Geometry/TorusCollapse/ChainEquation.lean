/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.TorusCollapse.ChainEquation

/-! # Equal momenta in a two-step minimizer with vanishing interior metric derivative -/

namespace MathlibExt.Geometry.TorusCollapse

example {G : SmoothMetric ℝ} {X : ℕ → ℝ} {x y : ℝ} (h : G.Minimizes X 2 x y)
    (h₁ : fderiv ℝ G.g (X 1) = 0) : G.momentum X 2 1 = G.momentum X 2 0 := by
  have he := h.equation (i := 0) (by decide)
  have hz : G.force (X 1) (SmoothMetric.velocity X 2 1) = 0 := by
    ext
    simp [SmoothMetric.force, h₁]
  rw [hz, smul_eq_zero, sub_eq_zero] at he
  exact he.resolve_left (by norm_num)

end MathlibExt.Geometry.TorusCollapse
