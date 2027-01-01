/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.HadamardProduct.WeightFlow

namespace MathlibExt.Analysis.Complex.HadamardProduct

-- For a single index the difference and differential identities reduce to X τ′ = τ.
example : ∃ p : Polynomial ℝ, p.eval 0 = 0 ∧ p.eval 1 = 1 ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ p.eval x) ∧ Polynomial.X * Polynomial.derivative p = p := by
  obtain ⟨w, τ, hw, ht, h⟩ := exists_polynomial_weights 1
  obtain ⟨hz, ho, hp, hd, he⟩ := h 1 le_rfl le_rfl
  rw [ht, hw, sub_zero, add_zero] at hd
  refine ⟨τ 1, hz, by simpa using ho, hd.symm ▸ hp, ?_⟩
  simpa [← hd] using he

end MathlibExt.Analysis.Complex.HadamardProduct
