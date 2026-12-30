/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
The proof of `traceNorm_eq_sum_sqrt_eigenvalues` adapts the square-matrix proof in
`QuantumInfo/ForMathlib/MatrixNorm/TraceNorm.lean` (Physlib).
Copyright (c) 2025 Alex Meiburg.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Alex Meiburg
-/

module

public import QuantumInfo.States.Mixed.MState
public import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm
public import Mathlib.Analysis.InnerProductSpace.SingularValues

/-!
# Realignment of separable bipartite states

The sum of the singular values of a separable state's realigned matrix is at most one.

## i. Overview

Realignment turns a Kronecker product of two local density matrices into a rank-one outer
product of their vectorized entries. Each vector has Euclidean norm at most one; convexity of
the trace norm then gives the criterion for a finite ensemble of product states.

## ii. Key results

* `Realignment.realign`: Chen and Wu's regrouping of the four matrix indices.
* `Realignment.rect_traceNorm_eq_sum_singularValues`: trace norm as a sum of singular values.
* `Realignment.traceNorm_realign_le_one`: the realignment criterion for separable states.

## iii. Table of contents

* §A: the realignment map.
* §B: rectangular trace norms and singular values.
* §C: density matrices and the separability criterion.

## iv. References

* K. Chen and L.-A. Wu, *A matrix realignment method for recognizing entanglement*,
Quantum Information and Computation 3 (2003), no. 3, 193–202
([DOI](https://doi.org/10.26421/QIC3.3-1)), read in
  [arXiv:quant-ph/0205017v5, §2, pp. 3–4](https://arxiv.org/pdf/quant-ph/0205017v5#page=3).
-/

namespace Realignment

open Matrix Finset
open scoped Matrix Kronecker

/-! ## A. The realignment map -/

/-- **Realignment of a bipartite matrix.**

For a matrix $Z$ on two subsystems of dimensions $m,n$, the $m^2$-by-$n^2$ matrix $R(Z)$ has
entry $R(Z)_{(i,j),(k,l)}=Z_{(i,k),(j,l)}$. The pair $(i,j)$ labels a block and $(k,l)$ an
entry of that block. In the source's column-stacking convention $i$ varies fastest in $(i,j)$
and $k$ varies fastest in $(k,l)$. No entry is conjugated.

Source: K. Chen and L.-A. Wu, *A matrix realignment method for recognizing entanglement*,
Quantum Information and Computation 3 (2003), no. 3, 193–202
([DOI](https://doi.org/10.26421/QIC3.3-1)), read in
[arXiv:quant-ph/0205017v5, §2, Eq. (2), p. 3](https://arxiv.org/pdf/quant-ph/0205017v5#page=3).
The pair indices here retain the source's two vectorization indices without flattening them. -/
@[expose] public def realign {a b : Type*} (Z : Matrix (a × b) (a × b) ℂ) :
    Matrix (a × a) (b × b) ℂ :=
  Matrix.of fun ij kl ↦ Z (ij.1, kl.1) (ij.2, kl.2)

/-! ## B. Rectangular trace norms and singular values -/

section

open scoped ComplexOrder MatrixOrder

variable {m n : Type*} [Fintype m] [Fintype n]

/- The triangle inequality for the trace norm of rectangular complex matrices. -/
private theorem rect_triangle (A B : Matrix m n ℂ) :
    (A + B).traceNorm ≤ A.traceNorm + B.traceNorm := by
  classical
  let I : Matrix (m ⊕ n) (m ⊕ n) ℂ := 1
  let U : Matrix (m ⊕ n) m ℂ := I.submatrix id Sum.inl
  let V : Matrix (m ⊕ n) n ℂ := I.submatrix id Sum.inr
  have hU : U.Isometry := Matrix.submatrix_one_id_right_isometry Sum.inl_injective
  have hV : V.Isometry := Matrix.submatrix_one_id_right_isometry Sum.inr_injective
  have h (X : Matrix m n ℂ) : (U * X * Vᴴ).traceNorm = X.traceNorm := by
    rw [Matrix.traceNorm_isometry_right hV, Matrix.traceNorm_isometry_left hU]
  simpa only [← Matrix.add_mul, ← Matrix.mul_add, h] using
    Matrix.traceNorm_add_le (U * A * Vᴴ) (U * B * Vᴴ)

/- For a complex vector on a finite index type, the dot product of its conjugate with itself is the
square of its Euclidean length, the square root of that product's real part. -/
private lemma star_dotProduct_self (w : m → ℂ) :
    star w ⬝ᵥ w = (√(star w ⬝ᵥ w).re : ℂ) ^ 2 := by
  have h := Complex.nonneg_iff.1 (dotProduct_star_self_nonneg w)
  rw [← Complex.ofReal_pow, Real.sq_sqrt h.1]
  exact Complex.ext rfl h.2.symm

/- The trace norm of the unconjugated outer product is the product of the two Euclidean lengths. -/
private theorem traceNorm_vecMulVec (u : m → ℂ) (v : n → ℂ) :
    (vecMulVec u v).traceNorm = √(star u ⬝ᵥ u).re * √(star v ⬝ᵥ v).re := by
  classical
  have hu := star_dotProduct_self u
  have hv := star_dotProduct_self v
  set a := √(star u ⬝ᵥ u).re
  set b := √(star v ⬝ᵥ v).re
  obtain hb | hb := eq_or_ne b 0
  · simp [dotProduct_star_self_eq_zero.1 (hv.trans (by simp [hb])), hb]
  have hP : (vecMulVec (star v) v).traceNorm = b ^ 2 := Complex.ofReal_injective <| by
    simpa [trace_vecMulVec, hv] using (posSemidef_vecMulVec_star_self v).traceNorm_eq_trace
  have gram : ((b : ℂ) • vecMulVec u v)ᴴ * ((b : ℂ) • vecMulVec u v) =
      ((a : ℂ) • vecMulVec (star v) v)ᴴ * ((a : ℂ) • vecMulVec (star v) v) := by
    simp [conjTranspose_vecMulVec, vecMulVec_mul_vecMulVec, vecMulVec_smul, dotProduct_comm v, hu,
      hv, pow_two, mul_smul, smul_comm b a]
  have key : ((b : ℂ) • vecMulVec u v).traceNorm = ((a : ℂ) • vecMulVec (star v) v).traceNorm := by
    rw [traceNorm, gram, ← traceNorm]
  rw [traceNorm_smul, traceNorm_smul, hP, Complex.norm_of_nonneg (Real.sqrt_nonneg _),
    Complex.norm_of_nonneg (Real.sqrt_nonneg _)] at key
  exact mul_left_cancel₀ hb (key.trans (by ring))

variable [DecidableEq n]

/- The trace norm of a rectangular matrix is the sum of the square roots of the
Gram matrix's eigenvalues, with multiplicity. -/
private theorem traceNorm_eq_sum_sqrt_eigenvalues (A : Matrix m n ℂ) :
    A.traceNorm = ∑ i, Real.sqrt ((isHermitian_conjTranspose_mul_self A).eigenvalues i) := by
  have h := isHermitian_conjTranspose_mul_self A
  rw [Matrix.traceNorm, CFC.sqrt_eq_real_sqrt _ (posSemidef_conjTranspose_mul_self A).nonneg,
    cfcₙ_eq_cfc, h.cfc_eq, Matrix.IsHermitian.cfc]
  simp [Matrix.trace_mul_comm, Matrix.mul_assoc]

/-- **Trace norm as a sum of singular values for rectangular matrices.**

For a complex matrix $A$ with $N$ columns, $\operatorname{tr}\sqrt{A^*A}$ equals the sum of
the first $N$ singular values of its Euclidean linear map, with multiplicity (including zeros).
This identifies the existing matrix trace norm with Mathlib's linear-map singular values.

Source: K. Chen and L.-A. Wu, *A matrix realignment method for recognizing entanglement*,
Quantum Information and Computation 3 (2003), no. 3, 193–202
([DOI](https://doi.org/10.26421/QIC3.3-1)), read in
[arXiv:quant-ph/0205017v5, §2, Eq. (3), p. 3](https://arxiv.org/pdf/quant-ph/0205017v5#page=3). -/
public theorem rect_traceNorm_eq_sum_singularValues (A : Matrix m n ℂ) :
    A.traceNorm = ∑ i ∈ Finset.range (Fintype.card n), A.toEuclideanLin.singularValues i := by
  classical
  let h := isHermitian_conjTranspose_mul_self A
  let T := A.toEuclideanLin
  have gram : (Aᴴ * A).toEuclideanLin = T.adjoint ∘ₗ T :=
    (toLpLin_mul_same 2 Aᴴ A).trans (congrArg (fun S ↦ S ∘ₗ T)
      (toEuclideanLin_conjTranspose_eq_adjoint A))
  have eig_congr {S U : Module.End ℂ (EuclideanSpace ℂ n)} (he : S = U)
      (hS : S.IsSymmetric) (hU : U.IsSymmetric) :
      hS.eigenvalues finrank_euclideanSpace = hU.eigenvalues finrank_euclideanSpace := by
    subst U
    rfl
  have eig : h.eigenvalues₀ = T.isSymmetric_adjoint_comp_self.eigenvalues finrank_euclideanSpace :=
    eig_congr gram _ _
  let e : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin _)
  calc
    A.traceNorm = ∑ i, Real.sqrt (h.eigenvalues i) := traceNorm_eq_sum_sqrt_eigenvalues A
    _ = ∑ j : Fin (Fintype.card n), T.singularValues (j : ℕ) := by
      refine Fintype.sum_equiv e.symm _ _ fun i ↦ ?_
      change Real.sqrt (h.eigenvalues₀ (e.symm i)) = T.singularValues (e.symm i : ℕ)
      rw [eig, T.singularValues_fin finrank_euclideanSpace]
    _ = _ := Fin.sum_univ_eq_sum_range (fun j ↦ T.singularValues j) _

end

/-! ## C. Density matrices and the separability criterion -/

/- The vector of entries of a density matrix has Euclidean norm at most one. -/
private lemma density_vec_norm_le_one {d : Type*} [Fintype d] [DecidableEq d] (ρ : MState d) :
    √(star (vec ρ.mᵀ) ⬝ᵥ vec ρ.mᵀ).re ≤ 1 := by
  rw [star_vec_dotProduct_vec, ρ.Hermitian.transpose.eq, ← transpose_mul, trace_transpose]
  exact Real.sqrt_le_one.2 ρ.purity.2.2

variable {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]

/-- **Trace-norm realignment criterion for separable bipartite density matrices.**

Let $\rho$ be a density matrix on a finite complex bipartite system. Suppose it is separable:
$\rho=\sum_i p_i A_i\otimes B_i$ for a finite family of positive semidefinite, trace-one
local matrices, with $p_i\ge0$ and $\sum_i p_i=1$. Regroup the indices by
$R(\rho)_{(i,j),(k,l)}=\rho_{(i,k),(j,l)}$. Then $\|R(\rho)\|_{\mathrm{tr}}\le 1$, where the
trace norm is the sum of singular values. Thus a value strictly above one certifies entanglement;
the converse is not asserted.

Source: K. Chen and L.-A. Wu, *A matrix realignment method for recognizing entanglement*,
Quantum Information and Computation 3 (2003), no. 3, 193–202
([DOI](https://doi.org/10.26421/QIC3.3-1)), read in
[arXiv:quant-ph/0205017v5, main theorem, pp. 3–4](https://arxiv.org/pdf/quant-ph/0205017v5#page=3). -/
public theorem traceNorm_realign_le_one (ρ : MState (a × b)) (h : ρ.IsSeparable) :
    (realign ρ.m).traceNorm ≤ 1 := by
  obtain ⟨s, q, hρ⟩ := h
  have hR : realign ρ.m = ∑ i, (q i : ℂ) • vecMulVec (vec i.1.1.mᵀ) (vec i.1.2.mᵀ) := by
    rw [← MState.mat_M, hρ, HermitianMat.mat_finset_sum]
    ext x y
    simp [realign, Matrix.sum_apply, vecMulVec_apply]
  rw [hR]
  refine (le_sum_of_subadditive _ traceNorm_zero.le rect_triangle _ _).trans
    ((sum_le_sum fun i _ ↦ ?_).trans_eq q.normalized)
  rw [traceNorm_smul, Complex.norm_of_nonneg (q i).2.1, traceNorm_vecMulVec]
  exact mul_le_of_le_one_right (q i).2.1 ((mul_le_of_le_one_left (Real.sqrt_nonneg _)
    (density_vec_norm_le_one _)).trans (density_vec_norm_le_one _))

end Realignment
