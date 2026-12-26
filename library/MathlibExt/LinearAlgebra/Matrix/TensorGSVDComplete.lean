/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import MathlibExt.LinearAlgebra.Matrix.TensorGSVD
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Existence and basis ambiguity in the tensor GSVD

We prove existence of a normalized matrix GSVD with antitone generalized singular value ratios,
block-orthogonal uniqueness relations between any two normalized GSVDs of the same matrix pair,
and existence of `TensorGSVD.MultiPair` in any positive finite number of matched modes.

## References

* P. Sankaranarayanan, T. E. Schomay, K. A. Aiello and O. Alter, PLoS ONE 10(4) (2015),
  e0121396, Mathematical Method: Tensor GSVD and S1 Appendix, Lemmas A and B.
-/

open Matrix

namespace Matrix.GSVD

section Helpers

-- Spectral decomposition of a real symmetric positive definite matrix.
private theorem real_spectral_pos {J : Type*} [Fintype J] [DecidableEq J]
    {M : Matrix J J ℝ} (hM : M.IsHermitian)
    (hpos : ∀ x : J → ℝ, x ≠ 0 → 0 < dotProduct x (M *ᵥ x)) :
    ∃ (U : Matrix J J ℝ) (d : J → ℝ),
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ (∀ j, 0 < d j) ∧ M = U * diagonal d * Uᵀ := by
  let U : Matrix J J ℝ := hM.eigenvectorUnitary.val
  have hU_star : Uᵀ = star U := rfl
  have hUtU : Uᵀ * U = 1 := by
    rw [hU_star]
    exact Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hUUt : U * Uᵀ = 1 := by
    rw [hU_star]
    exact Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hspec : M = U * diagonal hM.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, hU_star] using hM.spectral_theorem
  have hd : ∀ j, 0 < hM.eigenvalues j := by
    intro j
    have heq := hM.eigenvalues_eq j
    have hne : (hM.eigenvectorBasis j : J → ℝ) ≠ 0 := by
      intro hz
      have hnorm := hM.eigenvectorBasis.orthonormal.1 j
      have hzero : ‖hM.eigenvectorBasis j‖ = 0 := by
        rw [norm_eq_zero]
        exact PiLp.ext fun i => congrFun hz i
      linarith
    have hlt := hpos (hM.eigenvectorBasis j) hne
    simpa [heq] using hlt
  exact ⟨U, hM.eigenvalues, hUtU, hUUt, hd, hspec⟩

-- Full column rank implies `Aᵀ * A` is symmetric positive definite.
private theorem gram_pos_of_rank {K J : Type*} [Fintype K] [Fintype J]
    (A : Matrix K J ℝ) (hA : A.rank = Fintype.card J) :
    (Aᵀ * A).IsHermitian ∧
      ∀ x : J → ℝ, x ≠ 0 → 0 < dotProduct x ((Aᵀ * A) *ᵥ x) := by
  refine ⟨?_, ?_⟩
  · simp [Matrix.IsHermitian]
  · intro x hx
    have hker : LinearMap.ker A.mulVecLin = ⊥ := by
      have hrk := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
      have hdom : Module.finrank ℝ (J → ℝ) = Fintype.card J := Module.finrank_pi ℝ
      have hrange : Module.finrank ℝ (LinearMap.range A.mulVecLin) = Fintype.card J :=
        (Matrix.finrank_range_mulVecLin A).trans hA
      have h0 : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = 0 := by omega
      exact Submodule.finrank_eq_zero.mp h0
    have hAx : A *ᵥ x ≠ 0 := by
      intro h0
      have hmem : x ∈ LinearMap.ker A.mulVecLin := h0
      rw [hker, Submodule.mem_bot] at hmem
      exact hx hmem
    obtain ⟨k, hk⟩ : ∃ k, (A *ᵥ x) k ≠ 0 := Function.ne_iff.mp hAx
    have hdot : dotProduct x ((Aᵀ * A) *ᵥ x) = ∑ i : K, ((A *ᵥ x) i) ^ 2 := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp only [dotProduct, sq]
    rw [hdot]
    exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨k, Finset.mem_univ k, sq_pos_of_ne_zero hk⟩

-- Existence of a normalized matrix GSVD for any full-column-rank real matrix pair.
private theorem exists_gsvd {K H J : Type*} [Fintype K] [Fintype H] [Fintype J] [DecidableEq J]
    (A : Matrix K J ℝ) (B : Matrix H J ℝ)
    (hA : A.rank = Fintype.card J) (hB : B.rank = Fintype.card J) :
    Nonempty (Matrix.GSVD A B) := by
  obtain ⟨hAtA_herm, hAtA_pos⟩ := gram_pos_of_rank A hA
  obtain ⟨hBtB_herm, hBtB_pos⟩ := gram_pos_of_rank B hB
  obtain ⟨QB, lB, hQBtQ, hQBQBt, hlB, hBtB_eq⟩ := real_spectral_pos hBtB_herm hBtB_pos
  let S : Matrix J J ℝ := QB * diagonal (fun j => Real.sqrt (lB j)) * QBᵀ
  let Sinv : Matrix J J ℝ := QB * diagonal (fun j => (Real.sqrt (lB j))⁻¹) * QBᵀ
  have hS_trans : Sᵀ = S := by
    simp [S, Matrix.mul_assoc]
  have hSinv_trans : Sinvᵀ = Sinv := by
    simp [Sinv, Matrix.mul_assoc]
  have hS_Sinv : S * Sinv = 1 := by
    have hdiag : diagonal (fun j => Real.sqrt (lB j)) *
        diagonal (fun j => (Real.sqrt (lB j))⁻¹) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases h : i = j
      · subst h
        simp [mul_inv_cancel₀ (Real.sqrt_pos.mpr (hlB i)).ne']
      · simp [h]
    calc
      S * Sinv = QB * (diagonal (fun j => Real.sqrt (lB j)) * (QBᵀ * QB) *
          diagonal (fun j => (Real.sqrt (lB j))⁻¹)) * QBᵀ := by
        simp only [S, Sinv, Matrix.mul_assoc]
      _ = QB * 1 * QBᵀ := by rw [hQBtQ, Matrix.mul_one, hdiag]
      _ = 1 := by rw [Matrix.mul_one, hQBQBt]
  have hSinv_S : Sinv * S = 1 := mul_eq_one_comm.mp hS_Sinv
  have hSinv_BtB : Sinv * (Bᵀ * B) * Sinv = 1 := by
    have hdiag : diagonal (fun j => (Real.sqrt (lB j))⁻¹) * diagonal lB *
        diagonal (fun j => (Real.sqrt (lB j))⁻¹) = 1 := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases h : i = j
      · subst h
        have hpos := Real.sqrt_pos.mpr (hlB i)
        have hsq : Real.sqrt (lB i) * Real.sqrt (lB i) = lB i := Real.mul_self_sqrt (hlB i).le
        simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        field_simp [hpos.ne']
        linarith
      · simp [h]
    calc
      Sinv * (Bᵀ * B) * Sinv =
          QB * (diagonal (fun j => (Real.sqrt (lB j))⁻¹) * (QBᵀ * QB) *
            diagonal lB * (QBᵀ * QB) * diagonal (fun j => (Real.sqrt (lB j))⁻¹)) * QBᵀ := by
        rw [hBtB_eq]
        simp only [Sinv, Matrix.mul_assoc]
      _ = QB * 1 * QBᵀ := by rw [hQBtQ, Matrix.mul_one, Matrix.mul_one, hdiag]
      _ = 1 := by rw [Matrix.mul_one, hQBQBt]
  let M : Matrix J J ℝ := Sinv * (Aᵀ * A) * Sinv
  have hM_herm : M.IsHermitian := by
    change Mᴴ = M
    simp only [M, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose, hSinv_trans, Matrix.mul_assoc]
  have hM_pos : ∀ x : J → ℝ, x ≠ 0 → 0 < dotProduct x (M *ᵥ x) := by
    intro x hx
    have hSx : Sinv *ᵥ x ≠ 0 := by
      intro h0
      have h1 : S *ᵥ (Sinv *ᵥ x) = 0 := by rw [h0, Matrix.mulVec_zero]
      rw [Matrix.mulVec_mulVec, hS_Sinv, Matrix.one_mulVec] at h1
      exact hx h1
    have hdot : dotProduct x (M *ᵥ x) =
        dotProduct (Sinv *ᵥ x) ((Aᵀ * A) *ᵥ (Sinv *ᵥ x)) := by
      dsimp [M]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      conv_lhs => rw [← hSinv_trans, Matrix.vecMul_transpose]
      rw [hSinv_trans, Matrix.mulVec_mulVec x (Aᵀ * A) Sinv]
    rw [hdot]
    exact hAtA_pos (Sinv *ᵥ x) hSx
  obtain ⟨W, mu, hWtW, hWWt, hmu, hM_eq⟩ := real_spectral_pos hM_herm hM_pos
  have hWtMW : Wᵀ * M * W = diagonal mu := by
    calc
      Wᵀ * M * W = (Wᵀ * W) * diagonal mu * (Wᵀ * W) := by
        rw [hM_eq]
        simp only [Matrix.mul_assoc]
      _ = diagonal mu := by rw [hWtW, Matrix.one_mul, Matrix.mul_one]
  let X : Matrix J J ℝ := S * W
  let Xinv : Matrix J J ℝ := Wᵀ * Sinv
  have hX_Xinv : X * Xinv = 1 := by
    calc
      X * Xinv = S * (W * Wᵀ) * Sinv := by simp only [X, Xinv, Matrix.mul_assoc]
      _ = 1 := by rw [hWWt, Matrix.mul_one, hS_Sinv]
  have hXinv_X : Xinv * X = 1 := mul_eq_one_comm.mp hX_Xinv
  have hX_BtB : Xinv * (Bᵀ * B) * Xinvᵀ = 1 := by
    calc
      Xinv * (Bᵀ * B) * Xinvᵀ = Wᵀ * (Sinv * (Bᵀ * B) * Sinv) * W := by
        simp only [Xinv, Matrix.transpose_mul, Matrix.transpose_transpose, hSinv_trans,
          Matrix.mul_assoc]
      _ = 1 := by rw [hSinv_BtB, Matrix.mul_one, hWtW]
  have hX_AtA : Xinv * (Aᵀ * A) * Xinvᵀ = diagonal mu := by
    calc
      Xinv * (Aᵀ * A) * Xinvᵀ = Wᵀ * M * W := by
        simp only [Xinv, M, Matrix.transpose_mul, Matrix.transpose_transpose, hSinv_trans,
          Matrix.mul_assoc]
      _ = diagonal mu := hWtMW
  let colSq (j : J) : ℝ := ∑ i : J, (X i j) ^ 2
  have hcolSq_pos : ∀ j, 0 < colSq j := by
    intro j
    have hne : ∃ i, X i j ≠ 0 := by
      by_contra hall
      push Not at hall
      have h1 := congrFun (congrFun hXinv_X j) j
      simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h1
      have h0 : ∑ i : J, Xinv j i * X i j = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [hall i]
      linarith
    obtain ⟨i, hi⟩ := hne
    exact Finset.sum_pos' (fun k _ => sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
  let c (j : J) : ℝ := Real.sqrt (colSq j)
  have hc_pos : ∀ j, 0 < c j := fun j => Real.sqrt_pos.mpr (hcolSq_pos j)
  let Vmat : Matrix J J ℝ := X * diagonal (fun j => (c j)⁻¹)
  let Vinv : Matrix J J ℝ := diagonal c * Xinv
  have hV_mul : Vmat * Vinv = 1 := by
    have hdiag : diagonal (fun j => (c j)⁻¹) * diagonal c = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases h : i = j
      · subst h
        simp [inv_mul_cancel₀ (hc_pos i).ne']
      · simp [h]
    calc
      Vmat * Vinv = X * (diagonal (fun j => (c j)⁻¹) * diagonal c) * Xinv := by
        simp only [Vmat, Vinv, Matrix.mul_assoc]
      _ = 1 := by rw [hdiag, Matrix.mul_one, hX_Xinv]
  let Vunit : (Matrix J J ℝ)ˣ :=
    ⟨Vmat, Vinv, hV_mul, mul_eq_one_comm.mp hV_mul⟩
  let s₁ (j : J) : ℝ := Real.sqrt (mu j) * c j
  let s₂ (j : J) : ℝ := c j
  let U₁ : Matrix K J ℝ := A * Xinvᵀ * diagonal (fun j => (Real.sqrt (mu j))⁻¹)
  let U₂ : Matrix H J ℝ := B * Xinvᵀ
  have hV_trans : diagonal c * Vmatᵀ = Xᵀ := by
    have hdiag : diagonal c * diagonal (fun j => (c j)⁻¹) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases h : i = j
      · subst h
        simp [mul_inv_cancel₀ (hc_pos i).ne']
      · simp [h]
    calc
      diagonal c * Vmatᵀ = (diagonal c * diagonal (fun j => (c j)⁻¹)) * Xᵀ := by
        simp only [Vmat, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
      _ = Xᵀ := by rw [hdiag, Matrix.one_mul]
  refine ⟨{
    left₁ := U₁
    left₂ := U₂
    right := Vunit
    σ₁ := s₁
    σ₂ := s₂
    gram₁ := by
      have hdiag : diagonal (fun j => (Real.sqrt (mu j))⁻¹) * diagonal mu *
          diagonal (fun j => (Real.sqrt (mu j))⁻¹) = 1 := by
        rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        ext i j
        by_cases h : i = j
        · subst h
          have hpos := Real.sqrt_pos.mpr (hmu i)
          have hsq : Real.sqrt (mu i) * Real.sqrt (mu i) = mu i := Real.mul_self_sqrt (hmu i).le
          simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
          field_simp [hpos.ne']
          linarith
        · simp [h]
      calc
        U₁ᵀ * U₁ = diagonal (fun j => (Real.sqrt (mu j))⁻¹) *
            (Xinv * (Aᵀ * A) * Xinvᵀ) * diagonal (fun j => (Real.sqrt (mu j))⁻¹) := by
          simp only [U₁, Matrix.transpose_mul, Matrix.diagonal_transpose,
            Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = 1 := by rw [hX_AtA, hdiag]
    gram₂ := by
      calc
        U₂ᵀ * U₂ = Xinv * (Bᵀ * B) * Xinvᵀ := by
          simp only [U₂, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = 1 := hX_BtB
    normalized := fun j => by
      have hcol : ∀ i, Vunit.val i j = X i j * (c j)⁻¹ := fun i => by
        simp [Vunit, Vmat, Matrix.mul_diagonal]
      simp_rw [hcol, mul_pow, ← Finset.sum_mul]
      change colSq j * ((Real.sqrt (colSq j))⁻¹) ^ 2 = 1
      rw [inv_pow, Real.sq_sqrt (hcolSq_pos j).le]
      exact mul_inv_cancel₀ (hcolSq_pos j).ne'
    pos₁ := fun j => mul_pos (Real.sqrt_pos.mpr (hmu j)) (hc_pos j)
    pos₂ := hc_pos
    decomp₁ := by
      have hdiag : diagonal (fun j => (Real.sqrt (mu j))⁻¹) * diagonal s₁ = diagonal c := by
        rw [Matrix.diagonal_mul_diagonal]
        ext i j
        by_cases h : i = j
        · subst h
          have hpos := Real.sqrt_pos.mpr (hmu i)
          simp only [Matrix.diagonal_apply_eq, s₁]
          field_simp [hpos.ne']
        · simp [h]
      have hXt : Xinvᵀ * Xᵀ = 1 := by
        rw [← Matrix.transpose_mul, hX_Xinv, Matrix.transpose_one]
      calc
        A = A * (Xinvᵀ * Xᵀ) := by rw [hXt, Matrix.mul_one]
        _ = A * Xinvᵀ * (diagonal c * Vmatᵀ) := by rw [hV_trans, Matrix.mul_assoc]
        _ = U₁ * diagonal s₁ * Vunit.valᵀ := by
          rw [← hdiag]
          simp only [U₁, Vunit, Matrix.mul_assoc]
    decomp₂ := by
      have hXt : Xinvᵀ * Xᵀ = 1 := by
        rw [← Matrix.transpose_mul, hX_Xinv, Matrix.transpose_one]
      calc
        B = B * (Xinvᵀ * Xᵀ) := by rw [hXt, Matrix.mul_one]
        _ = U₂ * diagonal s₂ * Vunit.valᵀ := by
          rw [← hV_trans]
          simp only [U₂, s₂, Vunit, Matrix.mul_assoc]
  }⟩

-- Relabel the internal index of a matrix GSVD by a permutation `e : Equiv.Perm J`.
private noncomputable def permuteInternal {K H J : Type*} [Fintype K] [Fintype H] [Fintype J]
    [DecidableEq J] {A : Matrix K J ℝ} {B : Matrix H J ℝ}
    (g : Matrix.GSVD A B) (e : Equiv.Perm J) : Matrix.GSVD A B where
  left₁ := g.left₁.submatrix id e
  left₂ := g.left₂.submatrix id e
  right :=
    { val := g.right.val.submatrix id e
      inv := g.right.inv.submatrix e id
      val_inv := by
        ext i j
        have h := congrFun (congrFun g.right.val_inv i) j
        rw [Matrix.mul_apply] at h ⊢
        simpa only [Matrix.submatrix_apply, id_eq] using
          (Equiv.sum_comp e fun k => g.right.val i k * g.right.inv k j).trans h
      inv_val := by
        ext i j
        have h := congrFun (congrFun g.right.inv_val (e i)) (e j)
        simpa [Matrix.mul_apply, Matrix.one_apply] using h }
  σ₁ := g.σ₁ ∘ e
  σ₂ := g.σ₂ ∘ e
  gram₁ := by
    ext i j
    have h := congrFun (congrFun g.gram₁ (e i)) (e j)
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  gram₂ := by
    ext i j
    have h := congrFun (congrFun g.gram₂ (e i)) (e j)
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  normalized := fun j => g.normalized (e j)
  pos₁ := fun j => g.pos₁ (e j)
  pos₂ := fun j => g.pos₂ (e j)
  decomp₁ := by
    ext k j
    have h := congrFun (congrFun g.decomp₁ k) j
    rw [Matrix.mul_apply] at h ⊢
    simp only [Matrix.mul_diagonal, Matrix.submatrix_apply, Matrix.transpose_apply, id_eq,
      Function.comp_apply] at h ⊢
    exact h.trans (Equiv.sum_comp e fun a => g.left₁ k a * g.σ₁ a * g.right.val j a).symm
  decomp₂ := by
    ext h' j
    have h := congrFun (congrFun g.decomp₂ h') j
    rw [Matrix.mul_apply] at h ⊢
    simp only [Matrix.mul_diagonal, Matrix.submatrix_apply, Matrix.transpose_apply, id_eq,
      Function.comp_apply] at h ⊢
    exact h.trans (Equiv.sum_comp e fun a => g.left₂ h' a * g.σ₂ a * g.right.val j a).symm

end Helpers

/-- If $\operatorname{rank}A=\operatorname{rank}B=|J|$, then $(A,B)$ has a positive normalized
matrix GSVD `g` whose generalized ratios $\sigma_{1a}/\sigma_{2a}$ decrease along the given
linear order on the column labels `J`.

Source: P. Sankaranarayanan, T. E. Schomay, K. A. Aiello and O. Alter, PLoS ONE 10(4) (2015),
e0121396, Mathematical Method: Tensor GSVD, “Construction” (positive generalized singular values in
decreasing order of their ratios), and S1 Appendix, proof of Lemma A, which takes the existence of
the matrix GSVDs from its references [5, 6]: G. H. Golub and C. F. Van Loan, Matrix Computations,
4th ed., Johns Hopkins University Press (2012); R. A. Horn and C. R. Johnson, Matrix Analysis, 2nd
ed., Cambridge University Press (2012), <https://doi.org/10.1371/journal.pone.0121396>.

Sources: C. F. Van Loan, Generalizing the singular value decomposition, SIAM J. Numer. Anal. 13
(1976), 76–83, <https://doi.org/10.1137/0713009>; C. C. Paige and M. A. Saunders, Towards a
generalized singular value decomposition, SIAM J. Numer. Anal. 18 (1981), 398–405,
<https://doi.org/10.1137/0718026> (references [7] and [8] among the references [5–13] that the 2015
paper cites for the matrix GSVD). -/
public theorem exists_antitone {K H J : Type*} [Fintype K] [Fintype H] [Fintype J]
    [LinearOrder J] (A : Matrix K J ℝ) (B : Matrix H J ℝ)
    (hA : A.rank = Fintype.card J) (hB : B.rank = Fintype.card J) :
    ∃ g : Matrix.GSVD A B, Antitone fun a => g.σ₁ a / g.σ₂ a := by
  obtain ⟨g⟩ := exists_gsvd A B hA hB
  let φ : J ≃o Fin (Fintype.card J) :=
    (Fintype.orderIsoFinOfCardEq (α := J) (k := Fintype.card J) rfl).symm
  let negRatio : Fin (Fintype.card J) → ℝ :=
    fun k => -(g.σ₁ (φ.symm k) / g.σ₂ (φ.symm k))
  let τ : Equiv.Perm (Fin (Fintype.card J)) := Tuple.sort negRatio
  let e : Equiv.Perm J := (φ.toEquiv.trans τ).trans φ.toEquiv.symm
  refine ⟨permuteInternal g e, fun a b hab => ?_⟩
  have hmono : negRatio (τ (φ a)) ≤ negRatio (τ (φ b)) :=
    Tuple.monotone_sort negRatio (φ.monotone hab)
  have ha : e a = φ.symm (τ (φ a)) := rfl
  have hb : e b = φ.symm (τ (φ b)) := rfl
  change g.σ₁ (e b) / g.σ₂ (e b) ≤ g.σ₁ (e a) / g.σ₂ (e a)
  rw [ha, hb]
  dsimp only [negRatio] at hmono
  linarith

/-- Necessary relations between two normalized GSVDs `g` and `f` of the same matrix pair, with
frames $U_i,U_i'$, weights $\sigma_i,\sigma_i'$ and right factors $V,V'$: there are a
permutation $e$ and a matrix $Q$ with $Q^TQ=I$ such that
$\sigma_{1j}'/\sigma_{2j}'=\sigma_{1,e(j)}/\sigma_{2,e(j)}$, $Q_{ij}=0$ whenever
$\sigma_{1i}/\sigma_{2i}\ne\sigma_{1j}'/\sigma_{2j}'$, $U_i'=U_iQ$ for $i=1,2$ and
$V'\operatorname{diag}(\sigma_2')=V\operatorname{diag}(\sigma_2)Q$. So the ratios agree after
relabeling, the left frames differ by a common orthogonal change within equal-ratio blocks, and
the **weighted** common right columns transform by that change. If no other label of `g` has the
ratio of $e(j)$, then $Q_{e(j),j}=\pm1$. No converse about realizing prescribed transformations
is asserted.

Source: P. Sankaranarayanan, T. E. Schomay, K. A. Aiello and O. Alter, PLoS ONE 10(4) (2015),
e0121396, Mathematical Method: Tensor GSVD, “Existence, uniqueness and special cases”, and S1
Appendix, Lemma B: the basis vectors are unique except in degenerate subspaces of equal generalized
singular values and up to phase factors ±1. The relations here state the necessary part of that
uniqueness in these coordinates, with blocks of equal generalized ratios,
<https://doi.org/10.1371/journal.pone.0121396>. -/
public theorem unique_blocks {K H J : Type*} [Fintype K] [Fintype H]
    [Fintype J] [DecidableEq J] {A : Matrix K J ℝ} {B : Matrix H J ℝ} (g f : Matrix.GSVD A B) :
    ∃ (e : Equiv.Perm J) (Q : Matrix J J ℝ),
      (∀ j, f.σ₁ j / f.σ₂ j = g.σ₁ (e j) / g.σ₂ (e j)) ∧ Qᵀ * Q = 1 ∧
      (∀ i j, g.σ₁ i / g.σ₂ i ≠ f.σ₁ j / f.σ₂ j → Q i j = 0) ∧
      f.left₁ = g.left₁ * Q ∧ f.left₂ = g.left₂ * Q ∧
      f.right.val * diagonal f.σ₂ = g.right.val * diagonal g.σ₂ * Q ∧
      (∀ j, (∀ i, g.σ₁ i / g.σ₂ i = g.σ₁ (e j) / g.σ₂ (e j) → i = e j) →
        (Q (e j) j = 1 ∨ Q (e j) j = -1)) := by
  classical
  let Xg : Matrix J J ℝ := g.right.val * diagonal g.σ₂
  let Xf : Matrix J J ℝ := f.right.val * diagonal f.σ₂
  let Xginv : Matrix J J ℝ := diagonal (fun j => (g.σ₂ j)⁻¹) * g.right.inv
  let Xfinv : Matrix J J ℝ := diagonal (fun j => (f.σ₂ j)⁻¹) * f.right.inv
  have hdiag_inv (s : J → ℝ) (hs : ∀ j, 0 < s j) :
      diagonal s * diagonal (fun j => (s j)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h
      simp [mul_inv_cancel₀ (hs i).ne']
    · simp [h]
  have hXg_inv : Xg * Xginv = 1 := by
    calc
      Xg * Xginv = g.right.val * (diagonal g.σ₂ * diagonal (fun j => (g.σ₂ j)⁻¹)) *
          g.right.inv := by simp only [Xg, Xginv, Matrix.mul_assoc]
      _ = 1 := by rw [hdiag_inv g.σ₂ g.pos₂, Matrix.mul_one, g.right.val_inv]
  have hXf_inv : Xf * Xfinv = 1 := by
    calc
      Xf * Xfinv = f.right.val * (diagonal f.σ₂ * diagonal (fun j => (f.σ₂ j)⁻¹)) *
          f.right.inv := by simp only [Xf, Xfinv, Matrix.mul_assoc]
      _ = 1 := by rw [hdiag_inv f.σ₂ f.pos₂, Matrix.mul_one, f.right.val_inv]
  have hXginv_Xg : Xginv * Xg = 1 := mul_eq_one_comm.mp hXg_inv
  have hXfinv_Xf : Xfinv * Xf = 1 := mul_eq_one_comm.mp hXf_inv
  have hXg_trans : Xgᵀ = diagonal g.σ₂ * g.right.valᵀ := by
    simp [Xg, Matrix.transpose_mul]
  have hXf_trans : Xfᵀ = diagonal f.σ₂ * f.right.valᵀ := by
    simp [Xf, Matrix.transpose_mul]
  have hBg : B = g.left₂ * Xgᵀ := by
    calc
      B = g.left₂ * diagonal g.σ₂ * g.right.valᵀ := g.decomp₂
      _ = g.left₂ * Xgᵀ := by rw [hXg_trans, Matrix.mul_assoc]
  have hBf : B = f.left₂ * Xfᵀ := by
    calc
      B = f.left₂ * diagonal f.σ₂ * f.right.valᵀ := f.decomp₂
      _ = f.left₂ * Xfᵀ := by rw [hXf_trans, Matrix.mul_assoc]
  let Q : Matrix J J ℝ := g.left₂ᵀ * f.left₂
  have hXg_Q : Xgᵀ = Q * Xfᵀ := by
    calc
      Xgᵀ = (g.left₂ᵀ * g.left₂) * Xgᵀ := by rw [g.gram₂, Matrix.one_mul]
      _ = g.left₂ᵀ * (g.left₂ * Xgᵀ) := by rw [Matrix.mul_assoc]
      _ = g.left₂ᵀ * B := congrArg (g.left₂ᵀ * ·) hBg.symm
      _ = g.left₂ᵀ * (f.left₂ * Xfᵀ) := congrArg (g.left₂ᵀ * ·) hBf
      _ = Q * Xfᵀ := by rw [← Matrix.mul_assoc]
  have hXf_Qt : Xfᵀ = Qᵀ * Xgᵀ := by
    calc
      Xfᵀ = (f.left₂ᵀ * f.left₂) * Xfᵀ := by rw [f.gram₂, Matrix.one_mul]
      _ = f.left₂ᵀ * (f.left₂ * Xfᵀ) := by rw [Matrix.mul_assoc]
      _ = f.left₂ᵀ * B := congrArg (f.left₂ᵀ * ·) hBf.symm
      _ = f.left₂ᵀ * (g.left₂ * Xgᵀ) := congrArg (f.left₂ᵀ * ·) hBg
      _ = Qᵀ * Xgᵀ := by
        rw [← Matrix.mul_assoc]
        simp [Q, Matrix.transpose_mul]
  have hQtQ : Qᵀ * Q = 1 := by
    have h1 : Xfᵀ = (Qᵀ * Q) * Xfᵀ := by
      conv_lhs => rw [hXf_Qt, hXg_Q, ← Matrix.mul_assoc]
    have h2 := congrArg (· * Xfinvᵀ) h1
    have hXt : Xfᵀ * Xfinvᵀ = 1 := by
      rw [← Matrix.transpose_mul, hXfinv_Xf, Matrix.transpose_one]
    simpa only [Matrix.mul_assoc, hXt, Matrix.mul_one] using h2.symm
  have hQQt : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQtQ
  have hXf_eq : Xf = Xg * Q := by
    have h1 := congrArg Matrix.transpose hXg_Q
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose] at h1
    calc
      Xf = Xf * (Qᵀ * Q) := by rw [hQtQ, Matrix.mul_one]
      _ = (Xf * Qᵀ) * Q := by rw [← Matrix.mul_assoc]
      _ = Xg * Q := by rw [← h1]
  have hleft₂ : f.left₂ = g.left₂ * Q := by
    have h1 : f.left₂ * Xfᵀ = g.left₂ * Q * Xfᵀ := by
      calc
        f.left₂ * Xfᵀ = B := hBf.symm
        _ = g.left₂ * Xgᵀ := hBg
        _ = g.left₂ * Q * Xfᵀ := by rw [hXg_Q, ← Matrix.mul_assoc]
    have h2 := congrArg (· * Xfinvᵀ) h1
    have hXt : Xfᵀ * Xfinvᵀ = 1 := by
      rw [← Matrix.transpose_mul, hXfinv_Xf, Matrix.transpose_one]
    simpa only [Matrix.mul_assoc, hXt, Matrix.mul_one] using h2
  let rg (i : J) : ℝ := g.σ₁ i / g.σ₂ i
  let rf (j : J) : ℝ := f.σ₁ j / f.σ₂ j
  have hrg_pos : ∀ i, 0 < rg i := fun i => div_pos (g.pos₁ i) (g.pos₂ i)
  have hrf_pos : ∀ j, 0 < rf j := fun j => div_pos (f.pos₁ j) (f.pos₂ j)
  have hAg : A = g.left₁ * diagonal rg * Xgᵀ := by
    have hdiag : diagonal rg * diagonal g.σ₂ = diagonal g.σ₁ := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases h : i = j
      · subst h
        simp [rg, div_mul_cancel₀ _ (g.pos₂ i).ne']
      · simp [h]
    calc
      A = g.left₁ * diagonal g.σ₁ * g.right.valᵀ := g.decomp₁
      _ = g.left₁ * diagonal rg * Xgᵀ := by
        rw [hXg_trans, ← hdiag]
        simp only [Matrix.mul_assoc]
  have hAf : A = f.left₁ * diagonal rf * Xfᵀ := by
    have hdiag : diagonal rf * diagonal f.σ₂ = diagonal f.σ₁ := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases h : i = j
      · subst h
        simp [rf, div_mul_cancel₀ _ (f.pos₂ i).ne']
      · simp [h]
    calc
      A = f.left₁ * diagonal f.σ₁ * f.right.valᵀ := f.decomp₁
      _ = f.left₁ * diagonal rf * Xfᵀ := by
        rw [hXf_trans, ← hdiag]
        simp only [Matrix.mul_assoc]
  have hAtA_g : Aᵀ * A = Xg * diagonal (fun i => (rg i) ^ 2) * Xgᵀ := by
    have hsq : diagonal rg * diagonal rg = diagonal (fun i => (rg i) ^ 2) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      ring
    calc
      Aᵀ * A = (g.left₁ * diagonal rg * Xgᵀ)ᵀ * (g.left₁ * diagonal rg * Xgᵀ) := by
        exact congrArg (fun M => Mᵀ * M) hAg
      _ = Xg * (diagonal rg * (g.left₁ᵀ * g.left₁) * diagonal rg) * Xgᵀ := by
        simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.transpose_transpose,
          Matrix.mul_assoc]
      _ = Xg * diagonal (fun i => (rg i) ^ 2) * Xgᵀ := by
        rw [g.gram₁, Matrix.mul_one, hsq]
  have hAtA_f : Aᵀ * A = Xf * diagonal (fun j => (rf j) ^ 2) * Xfᵀ := by
    have hsq : diagonal rf * diagonal rf = diagonal (fun j => (rf j) ^ 2) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      funext j
      ring
    calc
      Aᵀ * A = (f.left₁ * diagonal rf * Xfᵀ)ᵀ * (f.left₁ * diagonal rf * Xfᵀ) := by
        exact congrArg (fun M => Mᵀ * M) hAf
      _ = Xf * (diagonal rf * (f.left₁ᵀ * f.left₁) * diagonal rf) * Xfᵀ := by
        simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.transpose_transpose,
          Matrix.mul_assoc]
      _ = Xf * diagonal (fun j => (rf j) ^ 2) * Xfᵀ := by
        rw [f.gram₁, Matrix.mul_one, hsq]
  have hdiag_sq_comm : diagonal (fun i => (rg i) ^ 2) * Q =
      Q * diagonal (fun j => (rf j) ^ 2) := by
    have h1 : Xg * diagonal (fun i => (rg i) ^ 2) * Xgᵀ =
        Xg * (Q * diagonal (fun j => (rf j) ^ 2) * Qᵀ) * Xgᵀ := by
      calc
        Xg * diagonal (fun i => (rg i) ^ 2) * Xgᵀ = Aᵀ * A := hAtA_g.symm
        _ = Xf * diagonal (fun j => (rf j) ^ 2) * Xfᵀ := hAtA_f
        _ = Xg * (Q * diagonal (fun j => (rf j) ^ 2) * Qᵀ) * Xgᵀ := by
          rw [hXf_eq]
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    have h2 := congrArg (fun M => Xginv * M * Xginvᵀ) h1
    have hXt : Xgᵀ * Xginvᵀ = 1 := by
      rw [← Matrix.transpose_mul, hXginv_Xg, Matrix.transpose_one]
    have h3 : diagonal (fun i => (rg i) ^ 2) = Q * diagonal (fun j => (rf j) ^ 2) * Qᵀ := by
      simpa only [Matrix.mul_assoc, hXt, Matrix.mul_one, ← Matrix.mul_assoc Xginv Xg, hXginv_Xg,
        Matrix.one_mul] using h2
    calc
      diagonal (fun i => (rg i) ^ 2) * Q =
          Q * diagonal (fun j => (rf j) ^ 2) * (Qᵀ * Q) := by
        rw [h3, Matrix.mul_assoc]
      _ = Q * diagonal (fun j => (rf j) ^ 2) := by rw [hQtQ, Matrix.mul_one]
  have hQ_zero : ∀ i j, rg i ≠ rf j → Q i j = 0 := by
    intro i j hne
    have hentry := congrFun (congrFun hdiag_sq_comm i) j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hentry
    have hsq_ne : (rg i) ^ 2 ≠ (rf j) ^ 2 := by
      intro hsq
      exact hne ((sq_eq_sq₀ (hrg_pos i).le (hrf_pos j).le).mp hsq)
    have hfactor : ((rg i) ^ 2 - (rf j) ^ 2) * Q i j = 0 := by linarith
    exact (mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr hsq_ne)
  have hdiag_comm : diagonal rg * Q = Q * diagonal rf := by
    ext i j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases h : rg i = rf j
    · rw [h, mul_comm]
    · simp [hQ_zero i j h]
  have hleft₁ : f.left₁ = g.left₁ * Q := by
    have h1 : f.left₁ * (diagonal rf * Xfᵀ) = (g.left₁ * Q) * (diagonal rf * Xfᵀ) := by
      calc
        f.left₁ * (diagonal rf * Xfᵀ) = f.left₁ * diagonal rf * Xfᵀ := by
          rw [Matrix.mul_assoc]
        _ = A := hAf.symm
        _ = g.left₁ * diagonal rg * Xgᵀ := hAg
        _ = g.left₁ * (diagonal rg * Q) * Xfᵀ := by rw [hXg_Q]; simp only [Matrix.mul_assoc]
        _ = (g.left₁ * Q) * (diagonal rf * Xfᵀ) := by
          rw [hdiag_comm]
          simp only [Matrix.mul_assoc]
    have h2 := congrArg (· * (Xfinvᵀ * diagonal (fun j => (rf j)⁻¹))) h1
    have hXt : Xfᵀ * Xfinvᵀ = 1 := by
      rw [← Matrix.transpose_mul, hXfinv_Xf, Matrix.transpose_one]
    have hinv : (diagonal rf * Xfᵀ) * (Xfinvᵀ * diagonal (fun j => (rf j)⁻¹)) = 1 := by
      calc
        _ = diagonal rf * (Xfᵀ * Xfinvᵀ) * diagonal (fun j => (rf j)⁻¹) := by
          simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hXt, Matrix.mul_one, hdiag_inv rf hrf_pos]
    simpa only [Matrix.mul_assoc, hinv, Matrix.mul_one] using h2
  -- Equal-ratio fibers have the same cardinality via the double sum of `(Q i j)^2`.
  have hfiber_card (c : ℝ) :
      Fintype.card {i : J // rg i = c} = Fintype.card {j : J // rf j = c} := by
    have hrow (i : J) : ∑ j : J, (Q i j) ^ 2 = 1 := by
      have h := congrFun (congrFun hQQt i) i
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, sq] using h
    have hcol (j : J) : ∑ i : J, (Q i j) ^ 2 = 1 := by
      have h := congrFun (congrFun hQtQ j) j
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, sq] using h
    let Sg : Finset J := Finset.univ.filter fun i => rg i = c
    let Sf : Finset J := Finset.univ.filter fun j => rf j = c
    have hsum1 : ∑ i ∈ Sg, ∑ j ∈ Sf, (Q i j) ^ 2 = (Sg.card : ℝ) := by
      calc
        ∑ i ∈ Sg, ∑ j ∈ Sf, (Q i j) ^ 2 = ∑ i ∈ Sg, ∑ j : J, (Q i j) ^ 2 := by
          apply Finset.sum_congr rfl
          intro i hi
          have hgi : rg i = c := (Finset.mem_filter.mp hi).2
          refine Finset.sum_subset (Finset.subset_univ Sf) fun j _ hj => ?_
          have hfj : rf j ≠ c := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
          simp [hQ_zero i j (hgi.symm ▸ hfj.symm)]
        _ = ∑ _i ∈ Sg, (1 : ℝ) := Finset.sum_congr rfl fun i _ => hrow i
        _ = (Sg.card : ℝ) := by simp
    have hsum2 : ∑ i ∈ Sg, ∑ j ∈ Sf, (Q i j) ^ 2 = (Sf.card : ℝ) := by
      rw [Finset.sum_comm]
      calc
        ∑ j ∈ Sf, ∑ i ∈ Sg, (Q i j) ^ 2 = ∑ j ∈ Sf, ∑ i : J, (Q i j) ^ 2 := by
          apply Finset.sum_congr rfl
          intro j hj
          have hfj : rf j = c := (Finset.mem_filter.mp hj).2
          refine Finset.sum_subset (Finset.subset_univ Sg) fun i _ hi => ?_
          have hgi : rg i ≠ c := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
          simp [hQ_zero i j (hfj.symm ▸ hgi)]
        _ = ∑ _j ∈ Sf, (1 : ℝ) := Finset.sum_congr rfl fun j _ => hcol j
        _ = (Sf.card : ℝ) := by simp
    have hcard_eq : Sg.card = Sf.card := by exact_mod_cast hsum1.symm.trans hsum2
    simpa only [Sg, Sf, Fintype.card_subtype] using hcard_eq
  let fiberEquiv (c : ℝ) : {j : J // rf j = c} ≃ {i : J // rg i = c} :=
    Fintype.equivOfCardEq (hfiber_card c).symm
  let e : Equiv.Perm J :=
    (Equiv.sigmaFiberEquiv rf).symm.trans <|
      (Equiv.sigmaCongrRight fiberEquiv).trans (Equiv.sigmaFiberEquiv rg)
  have he_ratio : ∀ j, rf j = rg (e j) := fun j =>
    ((fiberEquiv (rf j) ⟨j, rfl⟩).property).symm
  refine ⟨e, Q, he_ratio, hQtQ, hQ_zero, hleft₁, hleft₂, hXf_eq, ?_⟩
  intro j huniq
  have hcol : ∑ i : J, (Q i j) ^ 2 = 1 := by
    have h := congrFun (congrFun hQtQ j) j
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, sq] using h
  have hsq : (Q (e j) j) ^ 2 = 1 := by
    rw [← hcol]
    symm
    refine Finset.sum_eq_single (e j) (fun i _ hi => ?_) (fun h => absurd (Finset.mem_univ _) h)
    have hne : rg i ≠ rf j := fun h => hi (huniq i (h.trans (he_ratio j)))
    simp [hQ_zero i j hne]
  exact sq_eq_one_iff.mp hsq

end Matrix.GSVD

namespace TensorGSVD

/-- Existence in any positive finite number of matched modes: if
$\operatorname{rank}A=\operatorname{rank}B=\prod_j d_j$ and, for every mode $i$, `columnMode A i`
and `columnMode B i` have rank $d_i$, then a `MultiPair A B` exists.
The factors of the result are tied to all of these matricizations; the core is obtained by
contraction.

Source: P. Sankaranarayanan, T. E. Schomay, K. A. Aiello and O. Alter, PLoS ONE 10(4) (2015),
e0121396, S1 Appendix, Lemma A, whose proof notes that it holds for tensors of higher-than-third
order, <https://doi.org/10.1371/journal.pone.0121396>. -/
public theorem exists_multiPair {K H : Type*} [Fintype K] [Fintype H] {n : ℕ}
    (d : Fin (n + 1) → ℕ) (A : Matrix K ((j : Fin (n + 1)) → Fin (d j)) ℝ)
    (B : Matrix H ((j : Fin (n + 1)) → Fin (d j)) ℝ)
    (hA : A.rank = Fintype.card ((j : Fin (n + 1)) → Fin (d j)))
    (hB : B.rank = Fintype.card ((j : Fin (n + 1)) → Fin (d j)))
    (hxA : ∀ i, (columnMode A i).rank = d i) (hxB : ∀ i, (columnMode B i).rank = d i) :
    Nonempty (MultiPair A B) := by
  obtain ⟨grow⟩ := Matrix.GSVD.exists_gsvd A B hA hB
  have hcol : ∀ i : Fin (n + 1), Nonempty (Matrix.GSVD (columnMode A i) (columnMode B i)) := by
    intro i
    exact Matrix.GSVD.exists_gsvd (columnMode A i) (columnMode B i)
      (by simpa [Fintype.card_fin] using hxA i) (by simpa [Fintype.card_fin] using hxB i)
  exact ⟨⟨grow, fun i => Classical.choice (hcol i)⟩⟩

end TensorGSVD
