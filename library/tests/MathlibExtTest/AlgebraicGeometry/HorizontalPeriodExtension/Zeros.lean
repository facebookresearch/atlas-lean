/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.Zeros

/-! # Eventual positivity after continuous division at the zeros of a strip weight -/

namespace MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension

local notation "π₁" => Function.Periodic.qParam 1

example {f : ℂ → ℝ} (hf : StripWeight f) {c : ℂ} (hc : 1 ≤ c.im)
    (hq : ‖π₁ c‖ < ‖π₁ Complex.I‖ / 8) (hp : 0 < f c)
    (h : ∀ z : ℂ, 1 ≤ z.im → f z = 0 → ∃ g : ℂ → ℝ, ContinuousAt g z ∧
      ∀ᶠ t in nhds z, f t = g t * ‖π₁ t - π₁ z‖ ^ 2) :
    ∃ y : ℝ, ∀ z : ℂ, y ≤ z.im → 0 < f z := by
  apply hf.positive_above hc hq hp
  intro z hz he
  obtain ⟨g, hg, hfg⟩ := h z hz he
  have hq' : ContinuousAt (fun t => ‖π₁ t - π₁ z‖) z :=
    (Function.Periodic.continuous_qParam.continuousAt.sub continuousAt_const).norm
  apply (hg.mul hq').congr_of_eventuallyEq
  filter_upwards [hfg] with t ht
  rw [ht, Pi.mul_apply, mul_div_assoc, sq, mul_self_div_self]

end MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension
