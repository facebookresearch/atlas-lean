/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Orthogonal projection onto the column space

Solving the normal equation and applying the design matrix gives the orthogonal projection
onto the column space. The conjugate transpose handles both real and complex coordinates.

## Main results

- `Matrix.starProjection_range_eq_gramInverse`: the column space projector equals the operator
  represented by $A(A^*A)^{-1}A^*$ when the Gram matrix is invertible.
-/

public section

namespace Matrix

/-- **Orthogonal projection onto a column space.** Let $A$ be a rectangular real or complex matrix
with invertible Gram matrix $A^*A$. In standard coordinates the orthogonal projector onto the
span of its columns is $A(A^*A)^{-1}A^*$.

Sheldon Axler, *Linear Algebra Done Right*, 4th ed., §6C, Definition 6.55 (p. 214),
characterizes the projection by membership in the subspace and orthogonality of the residual;
6.69(b) (p. 221) writes the range projection as $TT^\dagger$ using the pseudoinverse.
The inverse-Gram matrix formula is proved here for arbitrary finite row and column labels,
including empty ones.

See also S. Treil, *Linear Algebra Done Wrong* (2017), Chapter 5, §4.2.
-/
theorem starProjection_range_eq_gramInverse {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) (hA : IsUnit (Aᴴ * A)) :
    A.toEuclideanLin.range.starProjection.toLinearMap = (A * (Aᴴ * A)⁻¹ * Aᴴ).toEuclideanLin := by
  let H := A * (Aᴴ * A)⁻¹ * Aᴴ
  have normal : Aᴴ * H = Aᴴ := by
    change Aᴴ * (A * (Aᴴ * A)⁻¹ * Aᴴ) = Aᴴ
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hA),
      Matrix.one_mul]
  apply LinearMap.ext
  intro b
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · refine ⟨((Aᴴ * A)⁻¹ * Aᴴ).toEuclideanLin b, ?_⟩
    simp only [Matrix.mul_assoc, toLpLin_mul_same, LinearMap.comp_apply]
  · rw [LinearMap.orthogonal_range, LinearMap.mem_ker, map_sub, sub_eq_zero,
      ← toEuclideanLin_conjTranspose_eq_adjoint]
    change Aᴴ.toEuclideanLin b = Aᴴ.toEuclideanLin (H.toEuclideanLin b)
    simpa only [toLpLin_mul_same, LinearMap.comp_apply] using
      congrArg (fun M : Matrix n m 𝕜 ↦ M.toEuclideanLin b) normal.symm

end Matrix
