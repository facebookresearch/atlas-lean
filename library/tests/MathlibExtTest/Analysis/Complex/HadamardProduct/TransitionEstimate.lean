/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.HadamardProduct.TransitionEstimate

namespace MathlibExt.Analysis.Complex.HadamardProduct

-- The order-one variation at zero step is p₁ / 2 + a₁ when p₀ = 1.
example : ∃ D : ℝ → (ℕ → ℂ) → (ℕ → ℂ) → ℂ,
    (Continuous fun u : ℝ × (ℕ → ℂ) × (ℕ → ℂ) => D u.1 u.2.1 u.2.2) ∧
    ∀ p a, p 0 = 1 → D 0 p a = p 1 / 2 + a 1 := by
  obtain ⟨Δ, hc, hz, -⟩ := exists_increment
  refine ⟨fun h p a => Δ h p a 1, hc 1, fun p a hp => ?_⟩
  simpa [Finset.sum_range_succ, hp] using hz p a 1 zero_lt_one

end MathlibExt.Analysis.Complex.HadamardProduct
