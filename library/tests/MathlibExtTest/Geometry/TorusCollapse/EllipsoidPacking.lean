/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.TorusCollapse.EllipsoidPacking
import Mathlib.Tactic.Linarith

/-! # The packing estimate at the limiting scale for one step in dimension one -/

namespace MathlibExt.Geometry.TorusCollapse.SmoothMetric

example {G : SmoothMetric ℝ} {B o : ℝ} (h : G.Bounds B) (hk : G.LowerBound) (S : Finset ℝ)
    (hu : ∀ x ∈ S, G.distance o x ≤ 1 / 100)
    (hs : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 / 400 ≤ G.distance x y) :
    S.card ≤ 32 := by
  simpa using packing h hk o S id (m := 1) (r := 1 / 400) (R := 1 / 100)
    (by decide) (by norm_num) (by norm_num) (by norm_num) hu hs

end MathlibExt.Geometry.TorusCollapse.SmoothMetric
