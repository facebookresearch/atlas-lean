/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.TorusCollapse.DistanceSlope

/-! # A nonpositive increase along locally constant comparison curves -/

namespace MathlibExt.Geometry.TorusCollapse

example (G : SmoothMetric ℝ) (f : ℝ → ℝ) (hc : Continuous f)
    (h : ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ᶠ s in nhds t, f s ≤ f t) : f 1 ≤ f 0 := by
  have he := G.increase_le_integral (r := fun _ => 0) zero_le_one hc.continuousOn continuous_const
    (fun t ht => ⟨fun _ => 0, 0, hasDerivAt_const _ _, by simp [SmoothMetric.sq],
      (h t ht).mono fun s hs => by rw [G.distance_self]; exact sub_nonpos.mpr hs⟩)
  simpa using he

end MathlibExt.Geometry.TorusCollapse
