/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Recovering eigenvector coordinates from principal-minor spectra

The adjugate of a diagonalizable matrix shifted by an eigenvalue is a scalar multiple of a
right/left eigenvector outer product. Taking a diagonal entry gives the eigenvector–eigenvalue
identity for a Hermitian matrix. Both formulas are multiplicative: there is no need to divide
by a spectral gap or to exclude repeated eigenvalues.
-/

namespace Matrix

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

private lemma adjugate_unit (S : (Matrix ι ι R)ˣ) : S.val.adjugate = S.val.det • S⁻¹.val := by
  calc
    _ = (S.val.adjugate * S.val) * S⁻¹.val := by simp only [Matrix.mul_assoc, Units.mul_inv,
      Matrix.mul_one]
    _ = _ := by rw [adjugate_mul, smul_mul_assoc, Matrix.one_mul]

private lemma adjugate_conjugate (S : (Matrix ι ι R)ˣ) (D : Matrix ι ι R) :
    (S.val * D * S⁻¹.val).adjugate = S.val * D.adjugate * S⁻¹.val := by
  have hd : S⁻¹.val.det * S.val.det = 1 := by rw [← det_mul, Units.inv_mul, det_one]
  rw [adjugate_mul_distrib, adjugate_mul_distrib, adjugate_unit, adjugate_unit, inv_inv,
    smul_mul_assoc, mul_smul_comm, mul_smul_comm, smul_smul, hd, one_smul, Matrix.mul_assoc]

/-- **The adjugate at an eigenvalue is a scaled outer product of dual eigenvectors.**
Suppose $A=S\operatorname{diag}(d)S^{-1}$ over a commutative ring. For each $i$, the adjugate
of $d_iI-A$ is the outer product of column $i$ of $S$ and row $i$ of $S^{-1}$, multiplied by
$\prod_{k\ne i}(d_i-d_k)$. No simplicity or nonvanishing-gap hypothesis is needed.

Source: P. B. Denton, S. J. Parke, T. Tao and X. Zhang, *Eigenvectors from eigenvalues: a survey
of a basic identity in linear algebra*, Bull. Amer. Math. Soc. 59 (2022), 31–58
(https://doi.org/10.1090/bull/1722), read in
[arXiv:1908.03795v3](https://arxiv.org/pdf/1908.03795v3), §2.1, Remark 4, p. 7, credited there
to V. Papanicolaou. Equation (11) gives the matrix identity for a dual eigenbasis over the
complex numbers. The remark extends the diagonal-entry identity (12) to commutative rings;
the full matrix identity over a commutative ring is derived here. -/
public theorem adjugate_eigenvalue_sub_of_diagonalization (A : Matrix ι ι R) (d : ι → R)
    (S : (Matrix ι ι R)ˣ) (hA : A = S.val * diagonal d * S⁻¹.val) (i : ι) :
    (scalar ι (d i) - A).adjugate = (∏ k ∈ Finset.univ.erase i, (d i - d k)) •
      vecMulVec (fun j => S.val j i) (fun j => S⁻¹.val i j) := by
  let g := fun k => d i - d k
  have hD : diagonal g = scalar ι (d i) - diagonal d := by
    rw [scalar_apply, ← diagonal_sub]
  have hshift : scalar ι (d i) - A = S.val * diagonal g * S⁻¹.val := by
    rw [hD, hA, Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    simp only [scalar_apply, ← smul_one_eq_diagonal, mul_smul_comm, Matrix.mul_one,
      smul_mul_assoc, Units.mul_inv]
  rw [hshift, adjugate_conjugate, adjugate_diagonal]
  ext j l
  rw [Matrix.mul_apply]
  have vanish (k : ι) (hk : k ≠ i) : ∏ u ∈ Finset.univ.erase k, g u = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hk.symm, Finset.mem_univ i⟩)
    exact sub_self _
  rw [Finset.sum_eq_single i]
  · simp [mul_diagonal, Matrix.smul_apply, vecMulVec_apply, g, mul_comm, mul_assoc]
  · intro k _ hk
    simp [mul_diagonal, vanish k hk]
  · simp

private theorem identity_basis_vector {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜} (hA : A.IsHermitian) (i j : Fin (n + 1)) :
    ‖hA.eigenvectorBasis i j‖ ^ 2 * (∏ k ∈ Finset.univ.erase i, (hA.eigenvalues i -
      hA.eigenvalues k)) = ∏ k, (hA.eigenvalues i - (hA.submatrix j.succAbove).eigenvalues k) := by
  let S := Unitary.toUnits hA.eigenvectorUnitary
  let d := fun k => (hA.eigenvalues k : 𝕜)
  have h := adjugate_eigenvalue_sub_of_diagonalization A d S hA.spectral_theorem i
  have hh := congrArg (fun B : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 => B j j) h
  change (scalar _ (d i) - A).adjugate j j =
    (∏ k ∈ Finset.univ.erase i, (d i - d k)) *
      (hA.eigenvectorBasis i j * star (hA.eigenvectorBasis i j)) at hh
  rw [adjugate_fin_succ_eq_det_submatrix] at hh
  have hsign : (-1 : 𝕜) ^ (j.val + j.val) = 1 := by rw [← two_mul, pow_mul]; simp
  have hdel : (scalar _ (d i) - A).submatrix j.succAbove j.succAbove =
      scalar (Fin n) (d i) - A.submatrix j.succAbove j.succAbove := by
    change (diagonal (fun _ => d i)).submatrix j.succAbove j.succAbove - _ = _
    rw [submatrix_diagonal _ _ j.succAbove_right_injective]; rfl
  rw [hsign, one_mul, hdel, ← eval_charpoly, (hA.submatrix j.succAbove).charpoly_eq] at hh
  have hnorm (z : 𝕜) : z * star z = ((‖z‖ ^ 2 : ℝ) : 𝕜) := by
    rw [RCLike.ofReal_pow]; exact RCLike.mul_conj z
  rw [hnorm] at hh
  apply RCLike.ofReal_injective (K := 𝕜)
  simp only [d, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    at hh
  push_cast
  rw [mul_comm]
  simpa only [RCLike.ofReal_pow] using hh.symm

-- At a simple eigenvalue, changing the unit eigenvector only changes its phase.
open Unitary in
private lemma norm_coord_of_simple {m 𝕜 : Type*} [Fintype m] [DecidableEq m] [RCLike 𝕜]
    {A : Matrix m m 𝕜} (hA : A.IsHermitian) (i : m) (v : EuclideanSpace 𝕜 m)
    (hv : A *ᵥ ⇑v = hA.eigenvalues i • ⇑v) (h₁ : ‖v‖ = 1)
    (hs : ∀ k ≠ i, hA.eigenvalues k ≠ hA.eigenvalues i) (j : m) :
    ‖v j‖ = ‖hA.eigenvectorBasis i j‖ := by
  let U := hA.eigenvectorUnitary
  let d := fun k => (hA.eigenvalues k : 𝕜)
  let w := (star U : Matrix m m 𝕜) *ᵥ ⇑v
  have back : (U : Matrix m m 𝕜) *ᵥ w = ⇑v := by
    rw [show (U : Matrix m m 𝕜) *ᵥ w = (U.val * ↑(star U)) *ᵥ ⇑v from mulVec_mulVec _ _ _,
      coe_mul_star_self, one_mulVec]
  have hw : diagonal d *ᵥ w = hA.eigenvalues i • w := by
    have hd : diagonal d = (star U : Matrix m m 𝕜) * A * U.val := by
      simpa only [d, U, Function.comp_def, conjStarAlgAut_star_apply] using
        hA.conjStarAlgAut_star_eigenvectorUnitary.symm
    rw [hd, ← mulVec_mulVec, back, ← mulVec_mulVec, hv, mulVec_smul]
  have supp (k : m) (hk : k ≠ i) : w k = 0 := by
    have e : d k * w k = d i * w k := calc
      d k * w k = (diagonal d *ᵥ w) k := by simp [mulVec, dotProduct, diagonal_apply]
      _ = hA.eigenvalues i • w k := congrFun hw k
      _ = _ := RCLike.real_smul_eq_coe_mul _ _
    exact (mul_eq_zero.mp (by rw [sub_mul, e, sub_self] : (d k - d i) * w k = 0)).resolve_left
      (sub_ne_zero.mpr (RCLike.ofReal_injective.ne (hs k hk)))
  have he : w = Pi.single i (w i) := funext fun k => by
    by_cases hk : k = i <;> simp [hk, supp]
  have hvec : v = w i • hA.eigenvectorBasis i := by
    apply PiLp.ext
    intro k
    have h := congrFun back k
    rw [he, mulVec_single] at h
    simpa [U, mul_comm] using h.symm
  have hnorm : ‖w i‖ = 1 := by
    rw [hvec, norm_smul, hA.eigenvectorBasis.orthonormal.norm_eq_one, mul_one] at h₁
    exact h₁
  rw [hvec, PiLp.smul_apply, norm_smul, hnorm, one_mul]

/-- **Eigenvector–eigenvalue identity for a Hermitian matrix.**
Let $A$ be a Hermitian matrix with eigenvalues $\lambda_k$, repeated according to multiplicity.
Let $v$ be any unit eigenvector for $\lambda_i$ and let $\mu_k$ be the eigenvalues of the
principal minor obtained by deleting row and column $j$. Then
$|v_j|^2\prod_{k\ne i}(\lambda_i-\lambda_k)=\prod_k(\lambda_i-\mu_k)$, also at repeated eigenvalues.

Source: P. B. Denton, S. J. Parke, T. Tao and X. Zhang, *Eigenvectors from eigenvalues: a survey
of a basic identity in linear algebra*, Bull. Amer. Math. Soc. 59 (2022), 31–58
(https://doi.org/10.1090/bull/1722), read in
[arXiv:1908.03795v3](https://arxiv.org/pdf/1908.03795v3), §1, Theorem 1, p. 2, equation (2);
§2.1, p. 6, equations (8)–(9). -/
public theorem IsHermitian.eigenvector_eigenvalue_identity {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜} (hA : A.IsHermitian) (i j : Fin (n + 1))
    (v : EuclideanSpace 𝕜 (Fin (n + 1))) (hv : A *ᵥ ⇑v = hA.eigenvalues i • ⇑v) (h₁ : ‖v‖ = 1) :
    ‖v j‖ ^ 2 * (∏ k ∈ Finset.univ.erase i, (hA.eigenvalues i - hA.eigenvalues k)) =
      ∏ k, (hA.eigenvalues i - (hA.submatrix j.succAbove).eigenvalues k) := by
  rw [← identity_basis_vector hA i j]
  by_cases hs : ∀ k ≠ i, hA.eigenvalues k ≠ hA.eigenvalues i
  · rw [norm_coord_of_simple hA i v hv h₁ hs j]
  · push Not at hs
    obtain ⟨k, hki, he⟩ := hs
    have hz : ∏ l ∈ Finset.univ.erase i, (hA.eigenvalues i - hA.eigenvalues l) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩) (sub_eq_zero.mpr he.symm)
    simp [hz]

end Matrix
