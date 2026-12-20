/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.InvRiemannZetaGrowth

/-! Tests for `MathlibExt.NumberTheory.LSeries.InvRiemannZetaGrowth`. -/

open MetaMathlibExt

namespace InvRiemannZetaGrowthTest

#check @exists_norm_inv_riemannZeta_le_rpow

/-- On the line `Re s = 1`: `|1/ζ(1 + it)| ≤ C |t|^A` for `|t| ≥ 2`. -/
example : ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ ∀ t : ℝ, 2 ≤ |t| →
    ‖(riemannZeta (1 + t * Complex.I))⁻¹‖ ≤ C * |t| ^ A := by
  obtain ⟨C, A, hC, hA, h⟩ := exists_norm_inv_riemannZeta_le_rpow 1
  refine ⟨C, A, hC, hA, fun t ht => ?_⟩
  have hre : (1 + t * Complex.I).re = 1 := by simp
  have him : (1 + t * Complex.I).im = t := by simp
  have := h (1 + t * Complex.I) hre.ge hre.le (by rw [him]; exact ht)
  rwa [him] at this

end InvRiemannZetaGrowthTest
