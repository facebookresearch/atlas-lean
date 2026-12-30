/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.HadamardProduct.PositiveRealPart

namespace MathlibExt.Analysis.Complex.HadamardProduct

-- The first two nonconstant characters on a three-point grid are orthogonal.
example : ∃ u : ℕ → ℂ, (∀ j, ‖u j‖ = 1) ∧
    ∑ j ∈ Finset.range 3, u j * (u j)⁻¹ ^ 2 = 0 := by
  obtain ⟨u, hu, h⟩ := exists_circle_grid 3 (by decide)
  exact ⟨u, hu, by simpa using h 1 2 (by decide) (by decide)⟩

example {p : ℂ → ℂ} (hp : DifferentiableOn ℂ p (Metric.ball 0 1)) (h0 : p 0 = 1)
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 ≤ (p z).re) : ‖deriv p 0‖ ≤ 2 := by
  simpa [Complex.wimanTaylorCoefficient] using coeff_norm_le_two hp h0 h 1

end MathlibExt.Analysis.Complex.HadamardProduct
