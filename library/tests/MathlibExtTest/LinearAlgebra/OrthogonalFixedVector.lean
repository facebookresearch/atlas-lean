/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.OrthogonalFixedVector

@[expose] public section

open Matrix Module

namespace MathlibExtTest.LinearAlgebra.OrthogonalFixedVector

-- Every rotation of `ℝ³`, given by a matrix `R` with `Rᵀ * R = 1` and `det R = 1`, fixes a unit
-- vector `u`, written in coordinates.
example (R : Matrix (Fin 3) (Fin 3) ℝ) (horth : Rᵀ * R = 1) (hdet : R.det = 1) :
    ∃ u : Fin 3 → ℝ, u 0 * u 0 + u 1 * u 1 + u 2 * u 2 = 1 ∧ R *ᵥ u = u := by
  obtain ⟨u, hu, hRu⟩ :=
    exists_dotProduct_self_eq_one_and_mulVec_eq_self_of_mem_specialOrthogonalGroup_of_odd_card
    (mem_specialOrthogonalGroup_iff.mpr ⟨(mem_orthogonalGroup_iff' _ ℝ).mpr horth, hdet⟩)
    (by simp; decide)
  exact ⟨u, by simpa [dotProduct, Fin.sum_univ_three] using hu, hRu⟩

/-- The quarter turn of the plane. -/
def quarterTurn : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

-- The oddness hypothesis is needed: the quarter turn is a rotation of the plane that fixes no
-- nonzero vector.
example : quarterTurn ∈ specialOrthogonalGroup (Fin 2) ℝ ∧
    ∀ v : Fin 2 → ℝ, quarterTurn *ᵥ v = v → v = 0 := by
  refine ⟨by simp [quarterTurn], fun v hv => ?_⟩
  have h0 := congrFun hv 0
  have h1 := congrFun hv 1
  simp [quarterTurn, mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  ext i
  fin_cases i <;> simp <;> linarith

-- A reflection of the plane (determinant `-1`, even dimension) fixes a nonzero vector and sends
-- another to its negative.
example : ∃ v ≠ 0, !![(1 : ℝ), 0; 0, -1] *ᵥ v = v := by
  refine exists_ne_zero_mulVec_eq_self_of_mem_orthogonalGroup_of_det_eq_neg_one_of_even_card ?_
    (by simp [det_fin_two]) (by simp)
  rw [mem_orthogonalGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

example : ∃ v ≠ 0, !![(1 : ℝ), 0; 0, -1] *ᵥ v = -v := by
  refine exists_ne_zero_mulVec_eq_neg_self_of_mem_orthogonalGroup_of_det_eq_neg_one ?_
    (by simp [det_fin_two])
  rw [mem_orthogonalGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

-- The determinant identity holds over any commutative ring, here `ℤ`.
example (A : Matrix (Fin 3) (Fin 3) ℤ) (hA : Aᵀ * A = 1) :
    (A - 1).det = -A.det * (A - 1).det := by
  simpa using det_sub_one_of_transpose_mul_self_eq_one hA

/-- Euclidean three-space. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

-- The linear-isometry versions.
example (f : Space →ₗᵢ[ℝ] Space) (hf : LinearMap.det f.toLinearMap = 1) :
    ∃ v : Space, ‖v‖ = 1 ∧ f v = v :=
  f.real_exists_norm_eq_one_and_apply_eq_self_of_det_eq_one_of_odd_finrank (by simp; decide) hf

example (f : Space →ₗᵢ[ℝ] Space) (hf : LinearMap.det f.toLinearMap = 1) :
    End.HasEigenvalue f.toLinearMap 1 :=
  f.real_hasEigenvalue_one_of_det_eq_one_of_odd_finrank (by simp; decide) hf

-- The identity of `ℝ³` is a rotation, with eigenvalue `1`.
example : End.HasEigenvalue (LinearIsometry.id (R := ℝ) (E := Space)).toLinearMap 1 :=
  LinearIsometry.id.real_hasEigenvalue_one_of_det_eq_one_of_odd_finrank (by simp; decide) (by simp)

-- An isometry of `ℝ³` of determinant `-1` has eigenvalue `-1`.
example (f : Space →ₗᵢ[ℝ] Space) (hf : LinearMap.det f.toLinearMap = -1) :
    End.HasEigenvalue f.toLinearMap (-1) :=
  f.real_hasEigenvalue_neg_one_of_det_eq_neg_one hf

-- An isometry of the plane of determinant `-1` has eigenvalue `1` (even dimension).
example (f : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hf : LinearMap.det f.toLinearMap = -1) : End.HasEigenvalue f.toLinearMap 1 :=
  f.real_hasEigenvalue_one_of_det_eq_neg_one_of_even_finrank (by simp) hf

-- The determinant of the adjoint, over `ℂ` (it is the complex conjugate).
example (A : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) :
    LinearMap.det (LinearMap.adjoint A) = starRingEnd ℂ (LinearMap.det A) :=
  LinearMap.det_adjoint A

-- The determinant of the adjoint.
example (A : Space →ₗ[ℝ] Space) : LinearMap.det (LinearMap.adjoint A) = LinearMap.det A := by
  simpa using LinearMap.det_adjoint A

end MathlibExtTest.LinearAlgebra.OrthogonalFixedVector
