/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.ProjectedRankApproximation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Tests for two-sided rank-constrained approximation

A complex example separates projection error from truncation error. A tie produces two
optimal cuts. Rectangular real factors select just one entry of a target matrix.
-/

open Matrix ProjectedApprox
open scoped Matrix.Norms.Frobenius

namespace MathlibExtTest.ProjectedRankApproximation

noncomputable section

private abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

private lemma frob_sq {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ} (M : Matrix (Fin m) (Fin n) 𝕜) :
    ‖M‖ ^ 2 = ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp only [Real.rpow_two]

private lemma diag_rank {n : ℕ} (v : Fin n → ℂ) :
    (diagonal v).rank = ∑ i, if v i ≠ 0 then 1 else 0 := by
  rw [rank_diagonal, Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter]

/-! ## Two rank-deficient factors, a complex phase, and an active rank bound -/

private abbrev P : Sq 3 := diagonal ![1, 1, 0]
private abbrev A : Sq 3 := diagonal ![2 * Complex.I, 1, 3]
private abbrev M : Sq 3 := diagonal ![2 * Complex.I, 1, 0]
private abbrev X : Sq 3 := diagonal ![2 * Complex.I, 0, 0]
private abbrev σ : Fin 3 → ℝ := ![2, 1, 0]

private def phase : unitaryGroup (Fin 3) ℂ :=
  ⟨diagonal ![Complex.I, 1, 1], mem_unitaryGroup_iff.mpr (by
    ext i j : 2
    fin_cases i <;> fin_cases j <;>
      norm_num [diagonal_mul, star_eq_conjTranspose, conjTranspose_apply, diagonal_apply,
        Matrix.one_apply, Complex.star_def])⟩

private lemma P_sq : P * P = P := by
  rw [P, diagonal_mul_diagonal]
  apply congrArg diagonal
  funext i; fin_cases i <;> norm_num

private lemma pinv_P : pinv P = P := by
  have h : P.IsHermitian := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> norm_num [P, conjTranspose_apply, diagonal_apply]
  exact ((eq_pinv_iff P P).mpr (by simp only [P_sq, h, and_self])).symm

private lemma project_A : P * pinv P * A * (pinv P * P) = M := by
  rw [pinv_P, P_sq]
  simp only [P, A, M, diagonal_mul_diagonal]
  apply congrArg diagonal
  funext i; fin_cases i <;> norm_num

private lemma cut_phase : cut phase 1 σ 1 = X := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;>
    norm_num [cut, phase, σ, X, diagonal_mul, diagonal_apply, mul_comm]

private lemma keep_X : P * X * P = X := by
  simp only [P, X, diagonal_mul_diagonal]
  apply congrArg diagonal
  funext i; fin_cases i <;> norm_num

example : P.rank = 2 ∧ M.rank = 2 ∧ X.rank = 1 := by
  norm_num [P, M, X, diag_rank, Fin.sum_univ_succ, Complex.I_ne_zero]

private lemma errors : ‖A - M‖ ^ 2 = 9 ∧ ‖M - X‖ ^ 2 = 1 ∧ ‖A - X‖ ^ 2 = 10 := by
  simp only [frob_sq]
  norm_num [A, M, X, Fin.sum_univ_succ, diagonal_apply, Matrix.sub_apply]

example : cut phase 1 σ 0 = 0 ∧ ‖A - (0 : Sq 3)‖ ^ 2 = 14 := by
  constructor
  · simp [cut]
    exact Matrix.mul_zero _
  · rw [frob_sq]
    norm_num [A, Fin.sum_univ_succ, diagonal_apply, norm_mul]

-- The theorem's actual output is X; the independent entrywise computation gives its value.
example (Y : Sq 3) (hY : Y.rank ≤ 1) : 10 ≤ ‖A - P * Y * P‖ ^ 2 := by
  have h := friedland_torokhti A P P 1 phase 1 σ
    (by intro j; fin_cases j <;> norm_num [σ])
    (by intro i j h; fin_cases i <;> fin_cases j <;> norm_num [σ] at *)
    (fun j hj ↦ (j.isLt.not_ge hj).elim) (by
      rw [project_A]
      ext i j : 2
      fin_cases i <;> fin_cases j <;>
        norm_num [phase, σ, M, diagonal_mul, diagonal_apply, mul_comm])
  have best := h.2 Y hY
  rw [pinv_P, cut_phase, keep_X, keep_X] at best
  exact errors.2.2 ▸ pow_le_pow_left₀ (norm_nonneg _) best 2

/-! ## A tie at the cutoff: the identity and swap bases -/

private abbrev E₀ : Sq 2 := diagonal ![1, 0]
private abbrev E₁ : Sq 2 := diagonal ![0, 1]
private abbrev ones : Fin 2 → ℝ := fun _ ↦ 1

private def swapU : unitaryGroup (Fin 2) ℂ :=
  ⟨!![0, 1; 1, 0], mem_unitaryGroup_iff.mpr (by
    ext i j : 2
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two,
      star_eq_conjTranspose, conjTranspose_apply, Matrix.one_apply])⟩

example (U : unitaryGroup (Fin 2) ℂ) :
    (1 : Sq 2) = U.val * diagonal (fun j ↦ (ones j : ℂ)) * star U.val := by
  simp [ones]

example : cut (1 : unitaryGroup (Fin 2) ℂ) 1 ones 1 = E₀ ∧ cut swapU swapU ones 1 = E₁ := by
  constructor <;> ext i j : 2 <;> fin_cases i <;> fin_cases j <;>
    norm_num [cut, ones, E₀, E₁, swapU, star_eq_conjTranspose, conjTranspose_apply,
      Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply, Matrix.one_apply, vecHead, vecTail]

example : E₀ ≠ E₁ ∧ E₀.rank = 1 ∧ E₁.rank = 1 := by
  refine ⟨fun h ↦ ?_, by norm_num [E₀, diag_rank, Fin.sum_univ_two],
    by norm_num [E₁, diag_rank, Fin.sum_univ_two]⟩
  have := congrArg (fun (N : Sq 2) ↦ N 0 0) h
  norm_num [E₀, E₁] at this

example : ‖(1 : Sq 2) - E₀‖ ^ 2 = 1 ∧ ‖(1 : Sq 2) - E₁‖ ^ 2 = 1 := by
  norm_num [frob_sq, E₀, E₁, Fin.sum_univ_two, Matrix.sub_apply, diagonal_apply, Matrix.one_apply]

-- Independently, any closer matrix would be invertible by the geometric series criterion.
example (Y : Sq 2) (hY : Y.rank ≤ 1) : 1 ≤ ‖1 - Y‖ ^ 2 := by
  suffices h : 1 ≤ ‖1 - Y‖ by nlinarith [sq_nonneg (‖1 - Y‖ - 1)]
  by_contra! h
  have hu : IsUnit Y := by simpa using (Units.oneSub (1 - Y) h).isUnit
  have hr := Matrix.rank_of_det_ne_zero ((Matrix.isUnit_iff_isUnit_det Y).mp hu).ne_zero
  simp [hr] at hY

/-! ## Real rectangular selectors: the only adjustable entry is the upper right -/

private abbrev Ar : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 0, 3]
private abbrev Br : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
private abbrev Cr : Matrix (Fin 1) (Fin 2) ℝ := !![0, 1]

example :
    let Z := Br.moorePenrose * EckartYoungFrobenius.truncSVD
      (Br * Br.moorePenrose * Ar * (Cr.moorePenrose * Cr)) 1 * Cr.moorePenrose
    Z = 1 ∧ ‖Ar - Br * Z * Cr‖ ^ 2 = 13 := by
  intro Z
  have error (Y : Matrix (Fin 1) (Fin 1) ℝ) : ‖Ar - Br * Y * Cr‖ ^ 2 = 13 + (1 - Y 0 0) ^ 2 := by
    rw [frob_sq]
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one]
    norm_num [Ar, Br, Cr, Fin.sum_univ_two, Real.norm_eq_abs]
    ring
  have h := (friedland_torokhti_real Ar Br Cr 1).2 1 (by simp)
  change ‖Ar - Br * Z * Cr‖ ≤ _ at h
  have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [error, error] at hh
  norm_num at hh
  have hz : Z 0 0 = 1 := by nlinarith [sq_nonneg (1 - Z 0 0)]
  constructor
  · ext i j : 2; fin_cases i; fin_cases j; simpa using hz
  · rw [error, hz]; norm_num

end

end MathlibExtTest.ProjectedRankApproximation
