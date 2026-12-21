/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Complex.Polynomial.Basic
import MathlibExt.LinearAlgebra.Eigenspace.DiagonalTriangular

namespace MathlibExtTest.LinearAlgebra.Eigenspace.DiagonalTriangular

open Module

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

-- Both entry conditions are witnessed by the very same ordered basis.
example {S T : End ℂ V} (h : Commute S T) (b₀ : Basis (Fin (finrank ℂ V)) ℂ V)
    (hS : (LinearMap.toMatrix b₀ b₀ S).IsDiag) :
    ∃ b : Basis (Fin (finrank ℂ V)) ℂ V, ∀ i j,
      (i ≠ j → LinearMap.toMatrix b b S i j = 0) ∧ (j < i → LinearMap.toMatrix b b T i j = 0) := by
  obtain ⟨b, hs, ht⟩ := h.exists_basis_isDiag_and_isUpperTriangular ⟨b₀, hS⟩
  exact ⟨b, fun _ _ ↦ ⟨fun hij ↦ hs hij, fun hij ↦ ht hij⟩⟩

-- Taking the first operator to be the identity puts no spectral hypothesis on the second.
example (T : End ℂ V) : ∃ b : Basis (Fin (finrank ℂ V)) ℂ V,
    (LinearMap.toMatrix b b T).IsUpperTriangular := by
  have hI : ∃ b : Basis (Fin (finrank ℂ V)) ℂ V,
      (LinearMap.toMatrix b b (1 : End ℂ V)).IsDiag := by
    refine ⟨finBasis ℂ V, ?_⟩
    simp [Module.End.one_eq_id]
  obtain ⟨b, _, hb⟩ := (Commute.one_left T).exists_basis_isDiag_and_isUpperTriangular hI
  exact ⟨b, hb⟩

end MathlibExtTest.LinearAlgebra.Eigenspace.DiagonalTriangular
