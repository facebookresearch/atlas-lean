/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.RealOperatorPolarDecomposition

open Module InnerProductSpace

namespace MathlibExtTest.Analysis.InnerProductSpace.RealOperatorPolarDecomposition

-- A singular map of a plane: the second basis vector maps to the first, and the first to zero.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (b : OrthonormalBasis (Fin 2) ℝ E) :
    ∃ (U : E ≃ₗᵢ[ℝ] E) (P : End ℝ E), P.IsPositive ∧ P (b 0) = 0 ∧ U (P (b 1)) = b 0 := by
  let T : End ℝ E := (rankOne ℝ (b 0) (b 1)).toLinearMap
  obtain ⟨U, P, hP, -, h⟩ := LinearMap.exists_orthogonal_positive_polar_real T
  refine ⟨U, P, hP, U.injective ?_, ?_⟩
  · have hz := (LinearMap.congr_fun h (b 0)).symm
    simpa [T, b.inner_eq_ite] using hz
  · have hv := (LinearMap.congr_fun h (b 1)).symm
    simpa [T, b.inner_eq_ite] using hv

-- For the zero map on a nonzero space the positive part vanishes, not the isometry.
example : ∃ (U : ℝ ≃ₗᵢ[ℝ] ℝ) (P : End ℝ ℝ), P = 0 ∧ ‖U 1‖ = 1 ∧
    (0 : End ℝ ℝ) = U.toLinearEquiv.toLinearMap ∘ₗ P := by
  obtain ⟨U, P, -, -, h⟩ := LinearMap.exists_orthogonal_positive_polar_real (0 : End ℝ ℝ)
  refine ⟨U, P, LinearMap.ext fun x ↦ U.injective ?_, by simp, h⟩
  simpa using (LinearMap.congr_fun h x).symm

end MathlibExtTest.Analysis.InnerProductSpace.RealOperatorPolarDecomposition
