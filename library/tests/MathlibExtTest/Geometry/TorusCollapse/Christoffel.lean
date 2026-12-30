/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.TorusCollapse.Christoffel
import Mathlib.Tactic.Positivity

/-! # A metric with nonconstant coefficient on the line -/

namespace MathlibExt.Geometry.TorusCollapse

example : ∃ G : SmoothMetric ℝ, ∀ x u v, G.g x u v = (1 + x ^ 2) * (u * v) := by
  let g := fun x : ℝ => (1 + x ^ 2) • ContinuousLinearMap.mul ℝ ℝ
  have hg : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) g := by
    refine contDiff_clm_apply_iff.mpr fun u => contDiff_clm_apply_iff.mpr fun v => ?_
    change ContDiff ℝ _ (fun x : ℝ => (1 + x ^ 2) * (u * v))
    fun_prop
  obtain ⟨G, hG⟩ := exists_metric hg
    (fun x u v => by simp [g, mul_comm u v])
    (fun x v hv => mul_pos (show 0 < 1 + x ^ 2 by positivity) (mul_self_pos.mpr hv))
  exact ⟨G, fun x u v => by rw [hG]; rfl⟩

end MathlibExt.Geometry.TorusCollapse
