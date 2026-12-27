/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.RectangularCompletionStationarity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tests for rectangular completion stationarity

On one full-row-rank completion line the stationary missing entry is nonzero. A different
family has a stationary point at which two arbitrarily small feasible perturbations give log
volumes on opposite sides of the base value.
-/

open Matrix

namespace RectangularSelection.OneMissingEntry

/- Only the top right entry varies. -/
private def A (x : ℝ) : Matrix (Fin 2) (Fin 3) ℝ := !![1, 0, x; 1, 1, 2]

/- The unobserved row-column pairs. -/
private def missing : Set (Fin 2 × Fin 3) := {(0, 2)}

/- The half log Gram determinant on this shape of matrices. -/
private noncomputable abbrev objective (B : Matrix (Fin 2) (Fin 3) ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (B * Bᵀ).det

private theorem missing_entry (x : ℝ) : A x 0 2 = x := rfl

/- Any two fills agree on every observed entry. -/
private theorem agree_off_missing (x y : ℝ) (i : Fin 2) (j : Fin 3) (h : (i, j) ∉ missing) :
    A x i j = A y i j := by
  fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (h rfl)

private theorem gram (x : ℝ) :
    A x * (A x)ᵀ = !![1 + x ^ 2, 1 + 2 * x; 1 + 2 * x, 6] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_three, A] <;> ring

private theorem det_gram (x : ℝ) : (A x * (A x)ᵀ).det = 3 + 2 * (x - 1) ^ 2 := by
  rw [gram, Matrix.det_fin_two_of]
  ring

private theorem det_gram_pos (x : ℝ) : 0 < (A x * (A x)ᵀ).det := by
  rw [det_gram]
  positivity

private theorem rank (x : ℝ) : (A x).rank = 2 := by
  rw [← Matrix.rank_self_mul_transpose (A x)]
  exact Matrix.rank_of_det_ne_zero (det_gram_pos x).ne'

private theorem pinv_formula (x : ℝ) :
    (A x).moorePenrose = (A x)ᵀ * (A x * (A x)ᵀ)⁻¹ := by
  let B := A x
  let X := Bᵀ * (B * Bᵀ)⁻¹
  have hBX : B * X = 1 := by
    change B * (Bᵀ * (B * Bᵀ)⁻¹) = 1
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (det_gram_pos x).ne')]
  suffices h : B.IsMoorePenroseInverse X from h.eq_moorePenrose.symm
  refine ⟨by rw [hBX, Matrix.one_mul], by rw [Matrix.mul_assoc, hBX, Matrix.mul_one],
    by rw [hBX, Matrix.transpose_one], ?_⟩
  simp only [X, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, Matrix.transpose_transpose,
    Matrix.mul_assoc]

-- Only the first column of the pseudoinverse is needed; use the two-by-two adjugate.
private theorem pinv_col_zero (x : ℝ) (j : Fin 3) :
    (A x).moorePenrose j 0 =
      (6 * A x 0 j - (1 + 2 * x) * A x 1 j) / (3 + 2 * (x - 1) ^ 2) := by
  rw [pinv_formula, Matrix.inv_def, det_gram, gram, Matrix.adjugate_fin_two_of, Ring.inverse_eq_inv]
  simp [Matrix.mul_apply, Fin.sum_univ_two, div_eq_mul_inv]
  ring

/- The pseudoinverse entry paired with the missing coordinate, for every fill. -/
private theorem pinv_missing (x : ℝ) :
    (A x).moorePenrose 2 0 = 2 * (x - 1) / (3 + 2 * (x - 1) ^ 2) := by
  rw [pinv_col_zero]
  change (6 * x - (1 + 2 * x) * 2) / _ = _
  ring

/- The masked pseudoinverse test vanishes at exactly the fill `1`. -/
private theorem pinv_mask_iff (x : ℝ) :
    (∀ i j, (i, j) ∈ missing → (A x).moorePenrose j i = 0) ↔ x = 1 := by
  have hd : 3 + 2 * (x - 1) ^ 2 ≠ 0 := (det_gram x) ▸ (det_gram_pos x).ne'
  constructor
  · intro h
    have hz := h 0 2 rfl
    rw [pinv_missing, div_eq_zero_iff] at hz
    rcases hz with h | h
    · linarith
    · contradiction
  · rintro rfl i j h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (i, j) = (0, 2) from h)
    norm_num [pinv_missing]

/- At the nonzero fill the paired entry really is zero. -/
private theorem pinv_one_missing : (A 1).moorePenrose 2 0 = 0 := by
  norm_num [pinv_missing]

/- An observed coordinate is not subject to the zero constraint. -/
private theorem pinv_one_observed : (A 1).moorePenrose 0 0 = 1 := by
  rw [pinv_col_zero]
  norm_num [A]

/- The zero-filled matrix has a nonzero pseudoinverse entry at the missing coordinate. -/
private theorem pinv_zero_missing : (A 0).moorePenrose 2 0 = -(2 / 5 : ℝ) := by
  norm_num [pinv_missing]

/- Differentiating the explicit scalar determinant recovers the actual pseudoinverse entry. -/
private theorem hasDerivAt_objective (x : ℝ) :
    HasDerivAt (fun s ↦ objective (A s)) ((A x).moorePenrose 2 0) x := by
  have hg : HasDerivAt (fun s : ℝ ↦ 3 + 2 * (s - 1) ^ 2) (4 * (x - 1)) x := by
    convert ((((hasDerivAt_id' x).sub_const 1).pow 2).const_mul 2).const_add 3 using 1
    norm_num
    ring
  have hd : 3 + 2 * (x - 1) ^ 2 ≠ 0 := (det_gram x) ▸ (det_gram_pos x).ne'
  simp only [objective, det_gram, pinv_missing]
  convert (hg.log hd).const_mul (1 / 2 : ℝ) using 1
  ring

-- The general criterion now singles out the fill `1` for this free entry.
example (x : ℝ) :
    (∀ H : Matrix (Fin 2) (Fin 3) ℝ, (∀ i j, (i, j) ∉ missing → H i j = 0) →
      HasDerivAt (fun t : ℝ ↦ objective (A x + t • H)) 0 0) ↔ x = 1 :=
  ((A x).stationary_half_log_det_rowGram_iff (rank x) missing).trans (pinv_mask_iff x)

/- The zero fill gives a larger objective than the stationary fill. -/
private theorem objective_one_lt_zero : objective (A 1) < objective (A 0) := by
  simp only [objective, det_gram]
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  apply Real.log_lt_log <;> norm_num

/- Even on the full-rank feasible set, the stationary completion is not a global maximizer. -/
private theorem not_isMaxOn_one :
    ¬ IsMaxOn objective {B | B.rank = 2 ∧ ∀ i j, (i, j) ∉ missing → B i j = A 1 i j} (A 1) := by
  intro h
  exact objective_one_lt_zero.not_ge <| isMaxOn_iff.mp h (A 0) ⟨rank 0, agree_off_missing 0 1⟩

end RectangularSelection.OneMissingEntry

namespace RectSaddle

/- The two-parameter family with the other four entries fixed. -/
private def B (x y : ℝ) : Matrix (Fin 2) (Fin 3) ℝ := !![1, x, 0; y, 1, 0]

/- The entries not prescribed by the completion mask. -/
private def Free (i : Fin 2) (j : Fin 3) : Prop := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)

private lemma fixed_entries (x y : ℝ) (i : Fin 2) (j : Fin 3) (h : ¬ Free i j) :
    B x y i j = B 0 0 i j := by
  fin_cases i <;> fin_cases j <;> first | rfl | exact (h (by unfold Free; decide)).elim

/- Half the log determinant of the row Gram matrix. -/
private noncomputable def J (A : Matrix (Fin 2) (Fin 3) ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (A * Aᵀ).det

private lemma gram_det (x y : ℝ) : (B x y * (B x y)ᵀ).det = (1 - x * y) ^ 2 := by
  simp only [Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply]
  simp [B]
  ring

private lemma objective (x y : ℝ) : J (B x y) = Real.log (1 - x * y) := by
  rw [J, gram_det, Real.log_pow]
  ring

private lemma full_rank {x y : ℝ} (h : 1 - x * y ≠ 0) : (B x y).rank = 2 := by
  simpa only [Matrix.rank_self_mul_transpose, Fintype.card_fin] using
    Matrix.rank_of_det_ne_zero (A := B x y * (B x y)ᵀ) (by rw [gram_det]; exact pow_ne_zero _ h)

private lemma rank_origin : (B 0 0).rank = 2 := full_rank (by norm_num)

private lemma moorePenrose_origin : (B 0 0).moorePenrose = !![1, 0; 0, 1; 0, 0] := by
  have hg : B 0 0 * (B 0 0)ᵀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [B, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.one_apply]
  have hp : IsMoorePenroseInverse (B 0 0) (B 0 0)ᵀ := by
    simp [IsMoorePenroseInverse, hg, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [← hp.eq_moorePenrose]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma moorePenrose_free (i : Fin 2) (j : Fin 3) (h : Free i j) :
    (B 0 0).moorePenrose j i = 0 := by
  rw [moorePenrose_origin]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

/- Every feasible direction has derivative zero, not just the coordinate directions. -/
private lemma stationary (a b : ℝ) : HasDerivAt (fun s => J (B (s * a) (s * b))) 0 0 := by
  simp only [objective]
  have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
    (((hasDerivAt_id (0 : ℝ)).mul_const a).mul ((hasDerivAt_id (0 : ℝ)).mul_const b))
  simpa using h.log (by simp)

/- At every scale `0 < t < 1`, both witnesses have full row rank and straddle the base value. -/
private theorem saddle {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    (B t t).rank = 2 ∧ (B t (-t)).rank = 2 ∧
      J (B t t) < J (B 0 0) ∧ J (B 0 0) < J (B t (-t)) := by
  have hlo : 0 < 1 - t * t := by nlinarith [mul_pos (sub_pos.mpr ht1) ht]
  have hhi : 1 < 1 - t * (-t) := by nlinarith [mul_pos ht ht]
  refine ⟨full_rank hlo.ne', full_rank (zero_lt_one.trans hhi).ne', ?_⟩
  simp only [objective, zero_mul, sub_zero, Real.log_one]
  exact ⟨Real.log_neg hlo (sub_lt_self _ (mul_pos ht ht)), Real.log_pos hhi⟩

-- Stationarity here applies to every supported matrix direction, not merely two axes.
example (H : Matrix (Fin 2) (Fin 3) ℝ) (hH : ∀ i j, ¬ Free i j → H i j = 0) :
    HasDerivAt (fun t : ℝ ↦ J (B 0 0 + t • H)) 0 0 :=
  ((B 0 0).stationary_half_log_det_rowGram_iff rank_origin {q | Free q.1 q.2}).mpr
    moorePenrose_free H hH

end RectSaddle

-- With no rows the Gram determinant is the empty product, independently of the perturbation.
example {n : ℕ} (A H : Matrix (Fin 0) (Fin n) ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.log ((A + t • H) * (A + t • H)ᵀ).det) 0 0 := by
  simpa only [Matrix.det_isEmpty, Real.log_one, mul_zero] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
