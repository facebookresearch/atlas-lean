/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.GramInterpolation

open Matrix InnerProductSpace

namespace MathlibExtTest.LinearAlgebra.Matrix.GramInterpolation

-- Axler's constant data do not require that the family span the ambient space.
example {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {m : ℕ}
    (u : Fin m → E) (hu : LinearIndependent 𝕜 u) : ∃ x : E, ∀ i, inner 𝕜 (u i) x = 1 :=
  ⟨_, (gram_inv_mulVec_min_norm u hu (fun _ ↦ 1)).1⟩

-- For an orthonormal complex family there is no conjugation of the prescribed coefficients.
-- A feasible competitor of at most the norm of the explicit solution must equal it.
example {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype ι] [DecidableEq ι]
    (u : ι → E) (hu : Orthonormal ℂ u) (b : ι → ℂ) (y : E)
    (hy : ∀ i, inner ℂ (u i) y = b i) (hn : ‖y‖ ≤ ‖∑ j, b j • u j‖) : y = ∑ j, b j • u j := by
  have h := (gram_inv_mulVec_min_norm u hu.linearIndependent b).2 y hy
  rw [gram_eq_one_iff_orthonormal.mpr hu, inv_one, one_mulVec] at h
  exact not_ne_iff.mp (fun hne ↦ (not_lt_of_ge hn) (h hne))

end MathlibExtTest.LinearAlgebra.Matrix.GramInterpolation
