/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.Growth
import Mathlib.Tactic.Linarith

/-! # An inverse power bound -/

namespace MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension

local notation "π₁" => Function.Periodic.qParam 1

example {f : ℂ → ℝ} (hf : StripWeight f) (hp : ∀ t : ℂ, 1 ≤ t.im → 0 < f t)
    (hl : ∀ t : ℂ, 1 ≤ t.im → Laplacian.laplacian (Real.log ∘ f) t ≤ 1 / t.im ^ 2) :
    ∃ n : ℕ, ∀ z : ℂ, 3 < z.im → ‖π₁ z ^ n‖ ^ 2 / f z ≤ 1 := by
  obtain ⟨n, h⟩ := hf.power_bound le_rfl hp zero_le_one hl
  refine ⟨n, fun z hz => ?_⟩
  rw [div_le_iff₀ (hp z (by linarith)), one_mul]
  exact h z (by linarith)

end MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension
