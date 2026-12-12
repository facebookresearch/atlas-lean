/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.MMatrix
public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Eigenvalues of triangular matrices and the Hurwitz property

The eigenvalues of a triangular square matrix over a field are exactly its diagonal entries.
Consequently a real triangular matrix is Hurwitz (every complex eigenvalue has negative real
part) exactly when every diagonal entry is negative. This is the usual way to read off the
linear stability of an equilibrium whose Jacobian becomes triangular after ordering the
variables.

## Main results

* `Matrix.IsLowerTriangular.mem_spectrum_iff`, `Matrix.IsUpperTriangular.mem_spectrum_iff`:
  `μ` is an eigenvalue of a triangular matrix `A` exactly when `μ = A i i` for some `i`.
* `Matrix.IsLowerTriangular.isHurwitz_iff`, `Matrix.IsUpperTriangular.isHurwitz_iff`: a real
  triangular matrix is Hurwitz exactly when all its diagonal entries are negative.

## References

* S. Axler, *Linear Algebra Done Right*, 3rd ed., Springer (2015), 5.32.
-/

@[expose] public section

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]

/-- **Eigenvalues of a lower-triangular matrix.** For a lower-triangular square matrix `A` over
a field `K`, `μ ∈ spectrum K A` exactly when `μ = A i i` for some index `i`.

Source: S. Axler, *Linear Algebra Done Right*, 3rd ed., Springer (2015), 5.32 (the eigenvalues
of an operator with an upper-triangular matrix are its diagonal entries), applied to the
transpose. -/
theorem IsLowerTriangular.mem_spectrum_iff {K : Type*} [Field K] {A : Matrix n n K}
    (hA : A.IsLowerTriangular) {μ : K} : μ ∈ spectrum K A ↔ ∃ i, A i i = μ := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly,
    Matrix.det_of_isLowerTriangular _ hA.charmatrix, Polynomial.IsRoot, Polynomial.eval_prod,
    Finset.prod_eq_zero_iff]
  simp [Matrix.charmatrix_apply_eq, sub_eq_zero, eq_comm]

/-- **Eigenvalues of an upper-triangular matrix.** For an upper-triangular square matrix `A` over
a field `K`, `μ ∈ spectrum K A` exactly when `μ = A i i` for some index `i`.

Source: S. Axler, *Linear Algebra Done Right*, 3rd ed., Springer (2015), 5.32. -/
theorem IsUpperTriangular.mem_spectrum_iff {K : Type*} [Field K] {A : Matrix n n K}
    (hA : A.IsUpperTriangular) {μ : K} : μ ∈ spectrum K A ↔ ∃ i, A i i = μ := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly,
    Matrix.det_of_isUpperTriangular hA.charmatrix, Polynomial.IsRoot, Polynomial.eval_prod,
    Finset.prod_eq_zero_iff]
  simp [Matrix.charmatrix_apply_eq, sub_eq_zero, eq_comm]

/-- **Hurwitz test for a lower-triangular matrix.** A real lower-triangular square matrix `A` is
Hurwitz (every complex eigenvalue has negative real part) exactly when `A i i < 0` for every
index `i`.

Source: S. Axler, *Linear Algebra Done Right*, 3rd ed., Springer (2015), 5.32 (the eigenvalues
of a triangular matrix are its diagonal entries), applied to the transpose. -/
theorem IsLowerTriangular.isHurwitz_iff {A : Matrix n n ℝ} (hA : A.IsLowerTriangular) :
    A.IsHurwitz ↔ ∀ i, A i i < 0 := by
  have hA' : (A.map (algebraMap ℝ ℂ)).IsLowerTriangular := fun i j h => by
    simp [hA h]
  constructor
  · intro h i
    simpa using h _ (hA'.mem_spectrum_iff.2 ⟨i, rfl⟩)
  · rintro h μ hμ
    obtain ⟨i, rfl⟩ := hA'.mem_spectrum_iff.1 hμ
    simpa using h i

/-- **Hurwitz test for an upper-triangular matrix.** A real upper-triangular square matrix `A` is
Hurwitz (every complex eigenvalue has negative real part) exactly when `A i i < 0` for every
index `i`.

Source: S. Axler, *Linear Algebra Done Right*, 3rd ed., Springer (2015), 5.32. -/
theorem IsUpperTriangular.isHurwitz_iff {A : Matrix n n ℝ} (hA : A.IsUpperTriangular) :
    A.IsHurwitz ↔ ∀ i, A i i < 0 := by
  have hA' : (A.map (algebraMap ℝ ℂ)).IsUpperTriangular := fun i j h => by
    simp [hA h]
  constructor
  · intro h i
    simpa using h _ (hA'.mem_spectrum_iff.2 ⟨i, rfl⟩)
  · rintro h μ hμ
    obtain ⟨i, rfl⟩ := hA'.mem_spectrum_iff.1 hμ
    simpa using h i

end Matrix
