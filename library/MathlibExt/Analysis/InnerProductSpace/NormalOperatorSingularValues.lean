/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.SingularValues
import MathlibExt.Analysis.InnerProductSpace.CompactSpectral

/-!
# Singular values of a complex normal endomorphism

In an orthonormal eigenbasis the Gram matrix has diagonal entries equal to the squared moduli
of the original eigenvalues. Taking square roots preserves their multiplicities, including at zero.
-/

@[expose] public section

namespace LinearMap

open Module
open MathlibExt.Analysis.InnerProductSpace.CompactSpectralWanted

private theorem roots_charpoly_complex_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℂ) : (Matrix.diagonal d).charpoly.roots = Finset.univ.val.map d := by
  rw [Matrix.charpoly_diagonal, Polynomial.roots_prod _ _
    (by simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero])]
  simp

/-- **Singular values of a normal operator.** For a normal endomorphism $T$ of a
finite-dimensional complex inner product space $E$, the multiset of its $\dim E$ singular
values equals the multiset obtained by taking the modulus of every root of its characteristic
polynomial, with algebraic multiplicity. This includes zero singular values in the domain-sized
list and does not require the eigenvalues to be ordered.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer (2024),
§7E, Exercise 7, p. 278 (https://linear.axler.net/LADR4e.pdf#page=292), for the list of singular
values of a complex normal operator, counting eigenvalues by eigenspace dimension. The equivalent
characteristic-root multiset formulation, including the empty list in dimension zero, is derived
here.
See also S. Treil, *Linear Algebra Done Wrong* (2017), Chapter 6, §4. -/
theorem singularValues_eq_norm_roots_charpoly_of_isStarNormal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (T : End ℂ E) (hT : IsStarNormal T) :
    (Finset.univ : Finset (Fin (finrank ℂ E))).val.map
      (fun i : Fin (finrank ℂ E) ↦ T.singularValues i) =
        T.charpoly.roots.map (fun z : ℂ ↦ ‖z‖) := by
  classical
  let _ := FiniteDimensional.completeSpace ℂ E
  let _ := FiniteDimensional.proper ℂ E
  let U := LinearMap.toContinuousLinearMap T
  have hU : IsStarNormal U := ⟨by ext x; exact DFunLike.congr_fun hT.star_comm_self.eq x⟩
  obtain ⟨ι, b, μ, -, he⟩ := compactNormal_hilbertBasis U
    (isCompactOperator_of_locallyCompactSpace_dom U) hU
  have : Finite ι := b.orthonormal.linearIndependent.finite
  let _ := Fintype.ofFinite ι
  let v := b.toOrthonormalBasis
  have hd : T.toMatrix v.toBasis v.toBasis = Matrix.diagonal μ := by
    ext i j
    have hj : T (v.toBasis j) = μ j • v.toBasis j := by simpa [v, U] using he j
    rw [toMatrix_apply, hj, map_smul, Basis.repr_self]
    by_cases hij : i = j
    · subst j; simp
    · simp [hij]
  have hg : (T.adjoint ∘ₗ T).toMatrix v.toBasis v.toBasis =
      Matrix.diagonal (fun i ↦ ((‖μ i‖ ^ 2 : ℝ) : ℂ)) := by
    rw [toMatrix_comp v.toBasis v.toBasis v.toBasis, toMatrix_adjoint v v, hd,
      Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    simp [RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have hroots := T.isSymmetric_adjoint_comp_self.roots_charpoly_eq_eigenvalues rfl
  rw [← charpoly_toMatrix _ v.toBasis, hg, roots_charpoly_complex_diagonal] at hroots
  have h := congrArg (Multiset.map (fun z : ℂ ↦ Real.sqrt z.re)) hroots
  rw [← charpoly_toMatrix _ v.toBasis, hd, roots_charpoly_complex_diagonal]
  simp only [Multiset.map_map, Function.comp_def, Complex.ofReal_re,
    Real.sqrt_sq (norm_nonneg _)] at h
  simpa [Multiset.map_map, Function.comp_def, ← T.singularValues_fin] using h.symm

end LinearMap
