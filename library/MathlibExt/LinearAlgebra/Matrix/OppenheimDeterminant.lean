/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Order
import MathlibExt.LinearAlgebra.Matrix.PosDef.DiagonalComparison
import Mathlib.Tactic.Ring

/-!
# Oppenheim's determinant inequality for the Hadamard product

For complex positive semidefinite inputs, the bound is immediate when the first determinant
vanishes. Otherwise, in positive order, a positive scalar can be subtracted from the first
diagonal entry while preserving positive semidefiniteness. Taking the Hadamard product of the
remainder with the second matrix and expanding along the first row reduces the bound to the
complementary principal blocks.
-/

open Matrix Finset
open scoped ComplexOrder

namespace HadamardDetBound

private abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev tailBlock {n : ℕ} (A : Sq (n + 1)) := A.submatrix Fin.succ Fin.succ
private abbrev spike (n : ℕ) (z : ℂ) : Sq (n + 1) := Matrix.single 0 0 z

/- Subtracting the first pivot from the first diagonal entry preserves positive
semidefiniteness. The pivot times the trailing principal minor is the determinant. -/
private theorem pivot_downdate {n : ℕ} (A : Sq (n + 1)) (hA : A.PosDef) :
    ∃ t : ℂ, 0 ≤ t ∧ (A - spike n t).PosSemidef ∧ A.det = t * (tailBlock A).det := by
  let d := A⁻¹ 0 0
  have hd : 0 < d := hA.inv.diag_pos
  have ht : 0 ≤ d⁻¹ := (RCLike.inv_pos_of_pos hd).le
  refine ⟨d⁻¹, ht, ?_, ?_⟩
  · have hs : (spike n d⁻¹).IsHermitian := by
      rw [IsHermitian, spike, conjTranspose_single, ht.star_eq]
    refine PosSemidef.of_dotProduct_mulVec_nonneg (hA.isHermitian.sub hs) fun x ↦ ?_
    let u := A⁻¹ *ᵥ Pi.single 0 1
    have hAu : A *ᵥ u = Pi.single 0 1 := by
      dsimp only [u]
      rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det A).mp hA.isUnit), one_mulVec]
    have hu : u 0 = d := by
      dsimp only [u]
      rw [mulVec_single_one]
      rfl
    have hcs : x 0 * star (x 0) ≤ (star x ⬝ᵥ A *ᵥ x) * d := by
      simpa only [hAu, dotProduct_single, mul_one, Pi.star_apply, star_star, hu,
        hd.le.star_eq] using hA.star_dotProduct_mulVec_mul_le x u
    simp only [sub_mulVec, dotProduct_sub, sub_nonneg, spike, single_mulVec_eq, dotProduct_smul,
      dotProduct_single, mul_one, smul_eq_mul, Pi.star_apply]
    calc
      (d⁻¹ * x 0) * star (x 0) = (x 0 * star (x 0)) * d⁻¹ := by ring
      _ ≤ ((star x ⬝ᵥ A *ᵥ x) * d) * d⁻¹ := mul_le_mul_of_nonneg_right hcs ht
      _ = _ := by rw [mul_assoc, mul_inv_cancel₀ hd.ne', mul_one]
  · have hminor : d * A.det = (tailBlock A).det :=
      (eq_div_iff hA.det_pos.ne').mp (inv_apply_self_eq_det_submatrix_div_det A 0)
    rw [← hminor, ← mul_assoc, inv_mul_cancel₀ hd.ne', one_mul]

/- Subtracting a spike at `(0, 0)` changes the determinant by its coefficient times
 the complementary principal minor. -/
private theorem det_sub_spike {n : ℕ} (M : Sq (n + 1)) (c : ℂ) :
    (M - spike n c).det = M.det - c * (tailBlock M).det := by
  have hzero (i : Fin n) : (0 : Fin (n + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
  have hminor (j : Fin (n + 1)) :
      (M - spike n c).submatrix Fin.succ j.succAbove = M.submatrix Fin.succ j.succAbove := by
    ext i k
    simp [spike, hzero]
  rw [det_succ_row_zero (M - spike n c), det_succ_row_zero M]
  simp [hminor, Fin.sum_univ_succ, spike, hzero, tailBlock, sub_mul]
  ring

/- A positive semidefinite spike remainder gives a pivot bound for the Hadamard determinant. -/
private theorem pivot_product_le {n : ℕ} (A B : Sq (n + 1)) (z : ℂ)
    (hsub : (A - spike n z).PosSemidef) (hB : B.PosSemidef) :
    (z * B 0 0) * ((tailBlock A) ⊙ (tailBlock B)).det ≤ (A ⊙ B).det := by
  have hspike : (A - spike n z) ⊙ B = (A ⊙ B) - spike n (z * B 0 0) := by
    ext i j
    by_cases h : 0 = i ∧ 0 = j
    · obtain ⟨rfl, rfl⟩ := h
      simp [spike, sub_mul]
    · simp [spike, h]
  have hdet := (hsub.hadamard hB).det_nonneg
  rw [hspike, det_sub_spike] at hdet
  exact sub_nonneg.mp hdet

private lemma prod_diag_bound {n : ℕ} (A B : Sq n) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A * B).det ≤ A.det * ∏ i, B i i := by
  rw [Matrix.det_mul]
  apply mul_le_mul_of_nonneg_left _ hA.det_nonneg
  have real_of_nonneg (z : ℂ) (hz : 0 ≤ z) : (z.re : ℂ) = z := by
    exact Complex.ext rfl (Complex.nonneg_iff.mp hz).2
  have h := Complex.real_le_real.mpr hB.det_re_le_prod_diag_re
  rw [real_of_nonneg _ hB.det_nonneg, Complex.ofReal_prod] at h
  simpa only [fun i ↦ real_of_nonneg _ (hB.diag_nonneg (i := i))] using h

private lemma det_mul_diag_le_hadamard :
    ∀ {n : ℕ} (A B : Sq n), A.PosSemidef → B.PosSemidef →
      A.det * (∏ i, B i i) ≤ (A ⊙ B).det := by
  intro n
  induction n with
  | zero => intro A B _ _; simp
  | succ n ih =>
    intro A B hA hB
    by_cases hzero : A.det = 0
    · simpa [hzero] using (hA.hadamard hB).det_nonneg
    obtain ⟨z, hz, hsub, hd⟩ := pivot_downdate A (hA.posDef_iff_det_ne_zero.mpr hzero)
    have ht := ih (tailBlock A) (tailBlock B) (hA.submatrix Fin.succ) (hB.submatrix Fin.succ)
    have hdiag : 0 ≤ B 0 0 := hB.diag_nonneg
    have hscale : 0 ≤ z * B 0 0 := mul_nonneg hz hdiag
    have hrec := mul_le_mul_of_nonneg_left ht hscale
    have hfinal := hrec.trans (pivot_product_le A B z hsub hB)
    rw [hd, Fin.prod_univ_succ]
    convert hfinal using 1
    change (z * (tailBlock A).det) * (B 0 0 * ∏ i : Fin n, B i.succ i.succ) =
      (z * B 0 0) * ((tailBlock A).det * ∏ i : Fin n, B i.succ i.succ)
    ac_rfl

end HadamardDetBound

open HadamardDetBound in
/-- **Oppenheim's determinant inequality.** For complex Hermitian positive semidefinite matrices
$A$ and $B$ of the same size, the determinant of their ordinary product is at most
$\det(A)\prod_i B_{ii}$, which is at most the determinant of their entrywise product.
The inputs may be singular.

Source: Y. Li and L. Feng, *An Oppenheim type determinantal inequality for the Khatri-Rao
product*, Operators and Matrices 15 (2021), no. 2, 693–701
([DOI](https://doi.org/10.7153/oam-2021-15-47)),
state this inequality in [arXiv:2003.04522v1, Eq. (2), p. 2](https://arxiv.org/pdf/2003.04522v1)
and attribute it to Oppenheim. The finite-label formulation and order-zero case are derived here. -/
public theorem Matrix.PosSemidef.oppenheim_det_hadamard {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A * B).det ≤ A.det * (∏ i, B i i) ∧ A.det * (∏ i, B i i) ≤ (A ⊙ B).det := by
  let e := (Fintype.equivFin ι).symm
  let A' := A.submatrix e e
  let B' := B.submatrix e e
  have hA' : A'.PosSemidef := hA.submatrix e
  have hB' : B'.PosSemidef := hB.submatrix e
  have hprod : (∏ i, B' i i) = ∏ i, B i i := e.prod_comp (fun i ↦ B i i)
  have hlo := prod_diag_bound A' B' hA' hB'
  have hup := det_mul_diag_le_hadamard A' B' hA' hB'
  have hAd : A'.det = A.det := det_submatrix_equiv_self e A
  have hBd : B'.det = B.det := det_submatrix_equiv_self e B
  have hHd : (A' ⊙ B').det = (A ⊙ B).det := det_submatrix_equiv_self e (A ⊙ B)
  rw [hprod, det_mul, hAd, hBd] at hlo
  rw [hprod, hAd, hHd] at hup
  exact ⟨by simpa only [det_mul] using hlo, hup⟩
