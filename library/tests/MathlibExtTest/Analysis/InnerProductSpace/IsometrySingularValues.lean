/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.IsometrySingularValues

namespace MathlibExtTest.Analysis.InnerProductSpace.IsometrySingularValues

open Module

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

-- An isometric embedding need not be onto: subspace inclusions have the required singular values.
example (U : Submodule 𝕜 E) (i : Fin (finrank 𝕜 U)) : U.subtype.singularValues i = 1 :=
  (U.subtype.isometry_iff_singularValues_fin_eq_one.mp U.subtypeₗᵢ.isometry) i

-- Conversely, the spectral condition rules out any nontrivial kernel.
example (T : E →ₗ[𝕜] F) (h : ∀ i : Fin (finrank 𝕜 E), T.singularValues i = 1) :
    Function.Injective T := (T.isometry_iff_singularValues_fin_eq_one.mpr h).injective

-- On a real line the sole singular value of the identity is one; the next entry is padding.
example : (LinearMap.id : ℝ →ₗ[ℝ] ℝ).singularValues 0 = 1 ∧
    (LinearMap.id : ℝ →ₗ[ℝ] ℝ).singularValues 1 = 0 := by
  let T : ℝ →ₗ[ℝ] ℝ := LinearMap.id
  exact ⟨T.isometry_iff_singularValues_fin_eq_one.mp isometry_id ⟨0, by simp⟩,
    T.singularValues_of_finrank_le (by simp)⟩

end MathlibExtTest.Analysis.InnerProductSpace.IsometrySingularValues
