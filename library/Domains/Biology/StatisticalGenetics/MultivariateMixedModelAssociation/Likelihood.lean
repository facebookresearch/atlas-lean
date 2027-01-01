/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.MultivariateMixedModelAssociation.Basic

/-!
# Block and scalar likelihoods for a multivariate mixed model

The block formula needs only positive row determinants. In particular it applies in a
neighbourhood along a line through a singular genetic covariance, even if the genetic
covariance alone ceases to be positive semidefinite.
-/

public section

namespace WantedExt.Biology.MultivariateMixedModelAssociationWanted

open Matrix WithLp
open scoped Kronecker MatrixOrder

variable {n d c : ℕ} {K U : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
  {Vg Ve R Q S : Matrix (Fin d) (Fin d) ℝ} {δ : Fin d → ℝ}

private lemma quadratic_congr {ι : Type} [Fintype ι] [DecidableEq ι]
    {T C B : Matrix ι ι ℝ} (ht : IsUnit T.det)
    (hb : T * C * Tᵀ * B = 1) (x : ι → ℝ) :
    x ⬝ᵥ C⁻¹ *ᵥ x = (T *ᵥ x) ⬝ᵥ B *ᵥ (T *ᵥ x) := by
  have hu : IsUnit T := (isUnit_iff_isUnit_det _).mpr ht
  have hinv : C⁻¹ = Tᵀ * B * T := by
    apply inv_eq_right_inv
    apply hu.mul_right_inj.mp
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hb, Matrix.one_mul,
      Matrix.mul_one]
  rw [hinv, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec _ Tᵀ,
    ← mulVec_transpose, transpose_transpose]

private lemma rotation_orthogonal (d : ℕ) (hU : Uᵀ * U = 1) :
    let T := (1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ Uᵀ
    T * Tᵀ = 1 := by
  dsimp only
  rw [← kroneckerMap_transpose, transpose_one, transpose_transpose,
    ← mul_kronecker_mul, Matrix.one_mul, hU, one_kronecker_one]

lemma covariance_det (hU : Uᵀ * U = 1) (hK : K = U * diagonal lam * Uᵀ)
    (Vg Ve : Matrix (Fin d) (Fin d) ℝ) :
    (Vg ⊗ₖ K + Ve ⊗ₖ 1).det = ∏ i, (rowCov (lam i) Vg Ve).det := by
  let T := (1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ Uᵀ
  have ht : T * Tᵀ = 1 := rotation_orthogonal d hU
  rw [← det_blockDiagonal, ← rotate_covariance hU hK]
  change _ = (T * _ * Tᵀ).det
  rw [det_mul, det_mul, mul_right_comm, ← det_mul, ht, det_one, one_mul]

private lemma block_quadratic (D : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (r : Matrix (Fin n) (Fin d) ℝ) :
    r.vec ⬝ᵥ blockDiagonal D *ᵥ r.vec = ∑ i, r i ⬝ᵥ D i *ᵥ r i := by
  have h (a : Fin d) (i : Fin n) : (blockDiagonal D *ᵥ r.vec) (a, i) = (D i *ᵥ r i) a := by
    simp [mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply, Matrix.vec, ite_mul]
  rw [dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [h]
  rfl

lemma likelihood_blocks (hU : Uᵀ * U = 1) (hK : K = U * diagonal lam * Uᵀ)
    (y : Matrix (Fin n) (Fin d) ℝ) (W : Matrix (Fin n) (Fin c) ℝ) (x : Fin n → ℝ)
    (A : Matrix (Fin c) (Fin d) ℝ) (β : Fin d → ℝ)
    (hp : ∀ i, 0 < (rowCov (lam i) Vg Ve).det) :
    logLikelihood y W x K A β Vg Ve =
      blockLogLikelihood lam (Uᵀ * (y - modelMean W x A β)) Vg Ve := by
  let C := Vg ⊗ₖ K + Ve ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)
  let T := (1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ Uᵀ
  let B := blockDiagonal (fun i => (rowCov (lam i) Vg Ve)⁻¹)
  have ht : T * Tᵀ = 1 := rotation_orthogonal d hU
  have hb : T * C * Tᵀ * B = 1 := by
    unfold T C B
    rw [rotate_covariance hU hK, ← blockDiagonal_mul]
    simp only [fun i => mul_nonsing_inv _ (hp i).ne'.isUnit]
    exact blockDiagonal_one
  have hq := quadratic_congr (isUnit_det_of_right_inverse ht) hb (y - modelMean W x A β).vec
  unfold T B at hq
  rw [← vec_mul_eq_mulVec, block_quadratic] at hq
  have hc : 0 < C.det := (covariance_det hU hK Vg Ve).symm ▸
    Finset.prod_pos (fun i _ => hp i)
  have hπ : 0 < 2 * Real.pi := by positivity
  change Real.log (MetaMathlibExt.multivariateGaussianPDFReal _ C _) = _
  rw [MetaMathlibExt.multivariateGaussianPDFReal,
    Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (by positivity), Real.log_inv, Real.log_inv,
    Real.log_pow, Real.log_sqrt hπ.le, Real.log_sqrt hc.le, Real.log_exp]
  change _ + (-((y - modelMean W x A β).vec ⬝ᵥ C⁻¹ *ᵥ (y - modelMean W x A β).vec) / 2) = _
  rw [hq]
  unfold C
  rw [covariance_det hU hK Vg Ve, Real.log_prod (fun i _ => (hp i).ne')]
  simp only [blockLogLikelihood, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, nsmul_eq_mul]
  ring

lemma whiten (he : Ve.PosDef) :
    (CFC.sqrt Ve)⁻¹ * Ve * ((CFC.sqrt Ve)⁻¹)ᵀ = 1 := by
  have hu : IsUnit (CFC.sqrt Ve).det := by
    rw [he.posSemidef.det_sqrt, RCLike.sqrt_real]
    exact (Real.sqrt_pos.mpr he.det_pos).ne'.isUnit
  have hs := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Ve)).inv.isHermitian.eq
  rw [conjTranspose_eq_transpose_of_trivial] at hs
  rw [hs]
  conv_lhs => arg 1; arg 2; rw [← CFC.sqrt_mul_sqrt_self _ he.posSemidef.nonneg]
  rw [← Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.one_mul, mul_nonsing_inv _ hu]

lemma trait_rotation (he : R * Ve * Rᵀ = 1) (hQ : Qᵀ * Q = 1)
    (hg : R * Vg * Rᵀ = Q * diagonal δ * Qᵀ) :
    let S := Qᵀ * R
    S * Ve * Sᵀ = 1 ∧ ∀ l : ℝ, S * rowCov l Vg Ve * Sᵀ = diagonal (fun k => l * δ k + 1) := by
  have hw : Qᵀ * R * Ve * (Qᵀ * R)ᵀ = 1 := by
    rw [transpose_mul, transpose_transpose, Matrix.mul_assoc Qᵀ R, Matrix.mul_assoc,
      ← Matrix.mul_assoc (R * Ve), he, Matrix.one_mul, hQ]
  have hv : Qᵀ * R * Vg * (Qᵀ * R)ᵀ = diagonal δ := by
    rw [transpose_mul, transpose_transpose, Matrix.mul_assoc Qᵀ R, Matrix.mul_assoc,
      ← Matrix.mul_assoc (R * Vg), ← Matrix.mul_assoc, rotate_diagonal hQ hg]
  refine ⟨hw, fun l => ?_⟩
  rw [rowCov, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hv, hw]
  ext i j
  by_cases h : i = j <;> simp [h]

lemma trait_logdet (he : Ve.PosDef) (hw : S * Ve * Sᵀ = 1) {D : Matrix (Fin d) (Fin d) ℝ}
    {v : Fin d → ℝ} (hv : ∀ k, 0 < v k) (hD : S * D * Sᵀ = diagonal v) :
    Real.log D.det = Real.log Ve.det + ∑ k, Real.log (v k) := by
  have h : D.det = Ve.det * ∏ k, v k := by
    rw [← det_diagonal, ← hD, det_mul, det_mul]
    calc
      D.det = (S * Ve * Sᵀ).det * D.det := by rw [hw, det_one, one_mul]
      _ = _ := by rw [det_mul, det_mul]; ring
  rw [h, Real.log_mul he.det_pos.ne' (Finset.prod_pos (fun k _ => hv k)).ne',
    Real.log_prod (fun k _ => (hv k).ne')]

lemma scalar_likelihood (r : Matrix (Fin n) (Fin d) ℝ) (he : Ve.PosDef) (hw : S * Ve * Sᵀ = 1)
    (hv : ∀ i k, 0 < lam i * δ k + 1)
    (hD : ∀ i, S * rowCov (lam i) Vg Ve * Sᵀ = diagonal (fun k => lam i * δ k + 1)) :
    blockLogLikelihood lam r Vg Ve =
      -(1 / 2 : ℝ) * ((n * d : ℕ) * Real.log (2 * Real.pi) + (n : ℝ) * Real.log Ve.det +
        ∑ i, ∑ k, (Real.log (lam i * δ k + 1) + (S *ᵥ r i) k ^ 2 / (lam i * δ k + 1))) := by
  have hq (i : Fin n) : r i ⬝ᵥ (rowCov (lam i) Vg Ve)⁻¹ *ᵥ r i =
      ∑ k, (S *ᵥ r i) k ^ 2 / (lam i * δ k + 1) := by
    have hs := isUnit_det_of_right_inverse ((Matrix.mul_assoc S Ve Sᵀ).symm.trans hw)
    have hb : S * rowCov (lam i) Vg Ve * Sᵀ * diagonal (fun k => (lam i * δ k + 1)⁻¹) = 1 := by
      rw [hD, diagonal_mul_diagonal]
      simp only [fun k => mul_inv_cancel₀ (hv i k).ne']
      rfl
    rw [quadratic_congr hs hb, dotProduct]
    apply Finset.sum_congr rfl
    intro k _
    rw [mulVec_diagonal, div_eq_mul_inv]
    ring
  simp only [blockLogLikelihood, hq, fun i => trait_logdet he hw (hv i) (hD i),
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_mul,
    nsmul_eq_mul]
  ring

end WantedExt.Biology.MultivariateMixedModelAssociationWanted
