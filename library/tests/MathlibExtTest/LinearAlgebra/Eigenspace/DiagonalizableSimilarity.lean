/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Eigenspace.DiagonalizableSimilarity
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Data.Fin.VecNotation

open Module

namespace MathlibExtTest.LinearAlgebra.Eigenspace.DiagonalizableSimilarity

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]

-- With simple eigenspaces it suffices to match the eigenvalue sets, even on different spaces.
example (S : End K V) (T : End K W) (hS : ⨆ μ : K, S.eigenspace μ = ⊤)
    (hT : ⨆ μ : K, T.eigenspace μ = ⊤) (h : ∀ μ, S.HasEigenvalue μ ↔ T.HasEigenvalue μ)
    (hs : ∀ μ, finrank K (S.eigenspace μ) ≤ 1) (ht : ∀ μ, finrank K (T.eigenspace μ) ≤ 1) :
    ∃ e : V ≃ₗ[K] W, e.conj S = T := by
  apply (S.exists_conj_eq_iff_finrank_eigenspace T hS hT).mpr
  intro μ
  have hs' := hs μ
  have ht' := ht μ
  have he : 1 ≤ finrank K (S.eigenspace μ) ↔ 1 ≤ finrank K (T.eigenspace μ) := by
    simpa only [End.hasEigenvalue_iff, Submodule.one_le_finrank_iff] using h μ
  omega

-- Same space and same eigenvalues, but zero has different multiplicities.
example : ¬ ∃ e : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ),
    e.conj (Matrix.diagonal ![0, 0, 1]).toLin' = (Matrix.diagonal ![0, 1, 1]).toLin' := by
  intro he
  have dim (d : Fin 3 → ℚ) : finrank ℚ (End.eigenspace (Matrix.diagonal d).toLin' 0) =
      (Finset.univ.filter fun i ↦ d i = 0).card := by
    rw [← Matrix.maxGenEigenspace_toLin'_diagonal_eq_eigenspace d,
      LinearMap.finrank_maxGenEigenspace_eq, Matrix.charpoly_toLin', Matrix.charpoly_diagonal,
      ← Polynomial.count_roots, Polynomial.roots_prod _ _
        (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero (d i))]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, Multiset.count_map]
    simp [← Finset.filter_val, eq_comm]
  have h := ((End.exists_conj_eq_iff_finrank_eigenspace _ _
    (Matrix.iSup_eigenspace_toLin'_diagonal_eq_top _)
    (Matrix.iSup_eigenspace_toLin'_diagonal_eq_top _)).mp he) 0
  rw [dim, dim] at h
  exact (by decide : ¬(Finset.univ.filter fun i : Fin 3 ↦ (![0, 0, 1] i : ℚ) = 0).card =
    (Finset.univ.filter fun i : Fin 3 ↦ (![0, 1, 1] i : ℚ) = 0).card) h

end MathlibExtTest.LinearAlgebra.Eigenspace.DiagonalizableSimilarity
