/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.WignerSemicircle
public import MathlibExt.Probability.StieltjesTransform

import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Schur complements and Ward identities for the Hermitian resolvent

We use the sign convention `(H - zI)⁻¹`, so the imaginary parts of the diagonal entries
are positive in the upper half-plane. The minor formulas keep the original indices.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open MathlibExt.Analysis.WignerSemicircleWanted.Analysis.WignerSemicircleProblem
open scoped ComplexConjugate

namespace MathlibExt.Probability.RandomMatrix.HermitianResolvent

/-- The open upper half-plane, as a subtype of `ℂ`. -/
abbrev U := {z : ℂ // 0 < z.im}

variable {V : Type} [Fintype V] [DecidableEq V] {H : Matrix V V ℂ}

/-- The resolvent `(H - zI)⁻¹` of a square complex matrix, zero at singular shifts. -/
def resol (H : Matrix V V ℂ) (z : ℂ) := (H - z • (1 : Matrix V V ℂ))⁻¹

/-- The resolvent at `z` of the principal submatrix of `H` obtained by deleting index `i`. -/
def minor (H : Matrix V V ℂ) (i : V) (z : ℂ) :=
  resol (H.submatrix (fun a : {a // a ≠ i} => a.val) (fun b : {b // b ≠ i} => b.val)) z

/-- The diagonal Schur denominator at `i`: `H i i - z` minus the product of the remaining
part of row `i`, the minor resolvent at `z`, and the remaining part of column `i`. -/
def diagonalDen (H : Matrix V V ℂ) (i : V) (z : ℂ) :=
  H i i - z - ∑ a : {a // a ≠ i}, ∑ b : {b // b ≠ i}, H i a.val * minor H i z a b * H b.val i

/-- For a Hermitian matrix on any finite index type and `z` in the upper half-plane,
the determinant of `H - zI` is a unit. The resolvent trace is the sum of `(λ - z)⁻¹` over the
real eigenvalues with multiplicity. -/
theorem spectral (h : H.IsHermitian) (z : U) :
    IsUnit (H - z.val • (1 : Matrix V V ℂ)).det ∧
      (resol H z.val).trace = ∑ i, ((h.eigenvalues i : ℂ) - z.val)⁻¹ := by
  let f := Unitary.conjStarAlgAut ℂ (Matrix V V ℂ) h.eigenvectorUnitary
  let d := fun i => (h.eigenvalues i : ℂ) - z.val
  have hd (i : V) : d i ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    exact z.property.ne (congrArg Complex.im he)
  have hshift : f (diagonal d) = H - z.val • (1 : Matrix V V ℂ) := by
    have hdiag : diagonal d = diagonal (fun i => (h.eigenvalues i : ℂ)) -
        z.val • (1 : Matrix V V ℂ) := by
      rw [smul_one_eq_diagonal, diagonal_sub]
    rw [hdiag, map_sub, map_smul, map_one]
    exact congrArg (· - z.val • (1 : Matrix V V ℂ)) h.spectral_theorem.symm
  have hm : (H - z.val • (1 : Matrix V V ℂ)) * f (diagonal fun i => (d i)⁻¹) = 1 := by
    rw [← hshift, ← map_mul, diagonal_mul_diagonal]
    simp [mul_inv_cancel₀ (hd _)]
  refine ⟨isUnit_det_of_right_inverse hm, ?_⟩
  unfold resol
  rw [inv_eq_right_inv hm]
  unfold f
  rw [Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self,
    Matrix.one_mul, trace_diagonal]

-- Restrict a row of G * B = 1 to the surviving columns and multiply by the minor inverse.
private lemma row_delete (k : V) {G B : Matrix V V ℂ}
    {D : Matrix {a // a ≠ k} {a // a ≠ k} ℂ} (hGB : G * B = 1)
    (hD : B.submatrix Subtype.val Subtype.val * D = 1) (i : V) (j : {a // a ≠ k}) :
    G i j.val = (∑ a : {a // a ≠ k}, (1 : Matrix V V ℂ) i a.val * D a j) -
      G i k * ∑ a : {a // a ≠ k}, B k a.val * D a j := by
  let e := fun a : {a // a ≠ k} => a.val
  let A := B.submatrix e e
  let r := fun a => G i (e a)
  have hr (a : {a // a ≠ k}) :
      (r ᵥ* A) a = (1 : Matrix V V ℂ) i a.val - G i k * B k a.val := by
    apply eq_sub_iff_add_eq.mpr
    rw [add_comm, ← hGB, Matrix.mul_apply, Fintype.sum_eq_add_sum_subtype_ne _ k]
    rfl
  calc
    G i j.val = ((r ᵥ* A) ᵥ* D) j := by
      rw [vecMul_vecMul, show A * D = 1 from hD, vecMul_one]
    _ = _ := by
      change (∑ a, (r ᵥ* A) a * D a j) = _
      simp only [hr, sub_mul, Finset.sum_sub_distrib, mul_assoc, Finset.mul_sum]

private lemma schur_entries (h : H.IsHermitian) (z : U) (k : V) :
    let G := resol H z.val
    G k k * diagonalDen H k z.val = 1 ∧
    (∀ j : {a // a ≠ k}, G k j.val = -G k k * ∑ a, H k a.val * minor H k z.val a j) ∧
    (∀ i : {a // a ≠ k}, G i.val k = -G k k * ∑ b, minor H k z.val i b * H b.val k) ∧
    ∀ i j : {a // a ≠ k}, G i.val j.val - minor H k z.val i j = G i.val k * G k j.val / G k k := by
  intro G
  let B := H - z.val • (1 : Matrix V V ℂ)
  let e := fun a : {a // a ≠ k} => a.val
  let D := minor H k z.val
  have hGB : G * B = 1 := nonsing_inv_mul _ (spectral h z).1
  have hBG : B * G = 1 := mul_nonsing_inv _ (spectral h z).1
  have hshift : B.submatrix e e = H.submatrix e e - z.val • 1 := by
    simp only [B, submatrix_sub, submatrix_smul, Pi.sub_apply, Pi.smul_apply,
      submatrix_one e Subtype.val_injective]
  have hD : B.submatrix e e * D = 1 := by
    rw [hshift]
    exact mul_nonsing_inv _ (spectral (h.submatrix e) z).1
  have hD' : D * B.submatrix e e = 1 := by
    rw [hshift]
    exact nonsing_inv_mul _ (spectral (h.submatrix e) z).1
  have hka (a : {a // a ≠ k}) : (1 : Matrix V V ℂ) k a.val = 0 := one_apply_ne a.property.symm
  have hrowB (a : {a // a ≠ k}) : B k a.val = H k a.val := by simp [B, hka]
  have hrow (j : {a // a ≠ k}) : G k j.val = -G k k * ∑ a, H k a.val * D a j := by
    simpa only [hka, zero_mul, Finset.sum_const_zero, zero_sub, neg_mul, hrowB] using
      row_delete k hGB hD k j
  -- Transpose both inverse equations, without assuming that G is Hermitian.
  have hcol (i : {a // a ≠ k}) : G i.val k = -G k k * ∑ b, D i b * H b.val k := by
    have ht : Gᵀ * Bᵀ = 1 := by rw [← transpose_mul, hBG, transpose_one]
    have hDt : Bᵀ.submatrix e e * Dᵀ = 1 := by
      rw [← transpose_submatrix, ← transpose_mul, hD', transpose_one]
    have hb (b : {a // a ≠ k}) : B b.val k = H b.val k := by simp [B, b.property]
    simpa only [transpose_apply, hka, zero_mul, Finset.sum_const_zero, zero_sub, neg_mul, hb,
      mul_comm (H _ k)] using row_delete k ht hDt k i
  have hden : G k k * diagonalDen H k z.val = 1 := by
    have hkk : B k k = H k k - z.val := by simp [B]
    have hmul : (B * G) k k = 1 := by rw [hBG, one_apply_eq]
    rw [Matrix.mul_apply, Fintype.sum_eq_add_sum_subtype_ne _ k, hkk] at hmul
    rw [diagonalDen, mul_sub, sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Eq.trans ?_ hmul
    congr 1
    · exact mul_comm _ _
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [hrowB, hcol]
      simp only [mul_assoc, ← Finset.mul_sum, neg_mul, mul_neg]
      exact congrArg Neg.neg (mul_left_comm _ _ _)
  refine ⟨hden, hrow, hcol, fun i j => ?_⟩
  have hid : (∑ a : {a // a ≠ k}, (1 : Matrix V V ℂ) i.val a.val * D a j) = D i j := by
    change ((1 : Matrix V V ℂ).submatrix e e * D) i j = _
    rw [submatrix_one e Subtype.val_injective, Matrix.one_mul]
  apply (eq_div_iff (left_ne_zero_of_mul_eq_one hden)).mpr
  rw [row_delete k hGB hD i.val j, hid, hrow]
  simp only [hrowB]
  change (D i j - _ - D i j) * _ = _
  ring

private lemma ward (h : H.IsHermitian) (z : U) :
    let G := resol H z.val
    ∀ i, (∑ j, ‖G i j‖ ^ 2) = (G i i).im / z.val.im := by
  intro G i
  let B := H - z.val • (1 : Matrix V V ℂ)
  have hdiff : Bᴴ - B = (z.val - conj z.val) • (1 : Matrix V V ℂ) := by
    unfold B
    rw [conjTranspose_sub, h.eq, conjTranspose_smul, conjTranspose_one,
      sub_sub_sub_cancel_left, sub_smul]
    rfl
  have hid : G - Gᴴ = (z.val - conj z.val) • (G * Gᴴ) := by
    change B⁻¹ - B⁻¹ᴴ = (z.val - conj z.val) • (B⁻¹ * B⁻¹ᴴ)
    rw [conjTranspose_nonsing_inv, Matrix.inv_sub_inv (isUnit_conjTranspose B).symm,
      hdiff, mul_smul_comm, Matrix.mul_one, smul_mul_assoc]
  have hnorm : (G * Gᴴ) i i = ((∑ j, ‖G i j‖ ^ 2 : ℝ) : ℂ) := by
    simp [Matrix.mul_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have he := congrArg (fun M : Matrix V V ℂ => (M i i).im) hid
  simp only [Matrix.sub_apply, conjTranspose_apply, Complex.star_def, Complex.sub_im,
    Complex.conj_im, Matrix.smul_apply, hnorm, smul_eq_mul, Complex.im_mul_ofReal] at he
  apply (eq_div_iff z.property.ne').mpr
  linarith

private lemma normalized_trace {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℂ}
    (h : A.IsHermitian) (z : U) :
    (resol A z.val).trace / (n : ℂ) =
      resolventTransform (empiricalSpectralMeasureHerm h) z.val := by
  rw [(spectral h z).2,
    ((stieltjesTransform_upperHalfPlane (empiricalSpectralMeasureHerm h)).1 _ z.property).2]
  unfold empiricalSpectralMeasureHerm
  rw [integral_smul_measure, integral_finsetSum_measure]
  · simp [Complex.real_smul, div_eq_mul_inv, mul_comm]
  · exact fun i _ => integrable_dirac (by simp)

/-- For a Hermitian `n × n` complex matrix with `n ≥ 2` and `Im z > 0`, `H - zI` is invertible.
Each diagonal resolvent entry has positive imaginary part and is the reciprocal of its Schur
denominator, whose imaginary part is negative. For `i ≠ j`, `G i j` equals both `-G i i` times
row `i` of `H` against column `j` of the minor resolvent deleting `i`, and `-G j j` times row
`i` of the minor resolvent deleting `j` against column `j` of `H`, using the surviving indices.
Deleting `k` subtracts `G i k * G k j / G k k` from every surviving entry, including `i = j`.
The squared norm of row `i` is `Im (G i i) / Im z` (Ward identity).

Derived here as well: the normalized trace equals the continuous Stieltjes transform of the
empirical spectral measure at `z`, and the mean squared row norm is its imaginary part divided
by `Im z`. The bound `_hn` keeps the stated size range; the proof needs only `n ≠ 0` because
the minor calculations allow an empty index type. -/
theorem schur_minor_ward {n : ℕ} [NeZero n] (_hn : 2 ≤ n)
    (H : Matrix (Fin n) (Fin n) ℂ) (h : H.IsHermitian) (z : U) :
    let G := resol H z.val
    let μ := empiricalSpectralMeasureHerm h
    let m : C(U, ℂ) := ⟨fun w => resolventTransform μ w.val,
      (stieltjesTransform_upperHalfPlane μ).2.continuousOn.domRestrict⟩
    IsUnit (H - z.val • (1 : Matrix (Fin n) (Fin n) ℂ)).det ∧
    (∀ i, 0 < (G i i).im ∧ (diagonalDen H i z.val).im < 0 ∧
      G i i = (diagonalDen H i z.val)⁻¹ ∧
      (∑ j, ‖G i j‖ ^ 2) = (G i i).im / z.val.im) ∧
    (∀ i j, ∀ hij : i ≠ j,
      G i j = -G i i * ∑ a : {a // a ≠ i}, H i a.val * minor H i z.val a ⟨j, hij.symm⟩ ∧
      G i j = -G j j * ∑ b : {b // b ≠ j}, minor H j z.val ⟨i, hij⟩ b * H b.val j) ∧
    (∀ i j k, ∀ hik : i ≠ k, ∀ hjk : j ≠ k,
      G i j - minor H k z.val ⟨i, hik⟩ ⟨j, hjk⟩ = G i k * G k j / G k k) ∧
    G.trace / (n : ℂ) = m z ∧ (∑ i, ∑ j, ‖G i j‖ ^ 2) / (n : ℝ) = (m z).im / z.val.im := by
  intro G μ m
  have htr : G.trace / (n : ℂ) = m z := normalized_trace h z
  have hw : ∀ i, (∑ j, ‖G i j‖ ^ 2) = (G i i).im / z.val.im := ward h z
  refine ⟨(spectral h z).1, ?_, ?_, ?_, htr, ?_⟩
  · intro i
    have hinv := (schur_entries h z i).1
    have hne : G i i ≠ 0 := left_ne_zero_of_mul_eq_one hinv
    have hpos : 0 < (G i i).im := by
      rw [← (eq_div_iff z.property.ne').mp (hw i)]
      exact mul_pos (Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ _,
        sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne)⟩) z.property
    refine ⟨hpos, ?_, eq_inv_of_mul_eq_one_left hinv, hw i⟩
    rw [eq_inv_of_mul_eq_one_right hinv, Complex.inv_im]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hpos) (Complex.normSq_pos.mpr hne)
  · exact fun i j hij => ⟨(schur_entries h z i).2.1 ⟨j, hij.symm⟩,
      (schur_entries h z j).2.2.1 ⟨i, hij⟩⟩
  · exact fun i j k hik hjk => (schur_entries h z k).2.2.2 ⟨i, hik⟩ ⟨j, hjk⟩
  · rw [← htr, ← Complex.ofReal_natCast, Complex.div_ofReal_im, trace, Complex.im_sum]
    simp only [hw, ← Finset.sum_div, diag_apply]
    exact div_right_comm _ _ _

end MathlibExt.Probability.RandomMatrix.HermitianResolvent
