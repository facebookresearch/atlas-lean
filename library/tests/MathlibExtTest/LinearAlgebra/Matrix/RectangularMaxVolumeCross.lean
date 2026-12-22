/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.RectangularMaxVolumeCross
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Maximum-volume rectangular pivots need not interpolate selected columns -/

open Matrix

namespace RectCrossTests

private abbrev A : Matrix (Fin 2) (Fin 3) ℝ := !![1, 1, 1; 1, 1, -1]
private abbrev e : Fin 1 ↪ Fin 2 := ⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩
private abbrev g : Fin 2 ↪ Fin 3 := Fin.castSuccEmb
private abbrev h : Fin 2 ↪ Fin 3 := (1 : Fin 3).succAboveOrderEmb.toEmbedding
@[simp] private lemma e_apply (i : Fin 1) : e i = 0 := rfl
private abbrev U : Matrix (Fin 1) (Fin 2) ℝ := !![1, 1]
private noncomputable abbrev V : Matrix (Fin 2) (Fin 1) ℝ := !![1 / 2; 1 / 2]

private lemma val (i : Fin 2) (j : Fin 3) : A i j * A i j = 1 := by
  fin_cases i <;> fin_cases j <;> norm_num [A]

private lemma volume (s : Fin 1 ↪ Fin 2) (t : Fin 2 ↪ Fin 3) :
    (A.submatrix s t * (A.submatrix s t)ᵀ).det = 2 := by
  rw [det_fin_one]; change (∑ j, A (s 0) (t j) * A (s 0) (t j)) = 2
  simp only [val, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_num

private lemma pinv : U.moorePenrose = V := by
  symm; apply IsMoorePenroseInverse.eq_moorePenrose
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [U, V, Matrix.mul_apply, transpose_apply, Fin.sum_univ_two]

private lemma rankU : U.rank = 1 := by
  have one : U * V = 1 := by ext i j; fin_cases i; fin_cases j; norm_num [U, V, Matrix.mul_apply]
  apply le_antisymm (rank_le_height U)
  have z := rank_mul_le_left U V; rwa [one, rank_one, Fintype.card_fin] at z

-- Pivot columns 0,1 give error 2 at the omitted (1,2) entry. Pivot columns 0,2 give
-- error 1 at the selected column 0 outside the pivot row. Both pivots have maximal volume √2.
example : let cross := fun t : Fin 2 ↪ Fin 3 ↦
      A - A.submatrix id t * (A.submatrix e t).moorePenrose * A.submatrix e id
    |cross g 1 2| = 2 ∧ |cross h 1 0| = 1 ∧
      2 ≤ Real.sqrt 3 * A.toEuclideanLin.singularValues 1 := by
  intro cross
  have u₁ : A.submatrix e g = U := by ext i j; fin_cases i; fin_cases j <;> rfl
  have u₂ : A.submatrix e h = U := by ext i j; fin_cases i; fin_cases j <;> rfl
  have result (t : Fin 2 ↪ Fin 3) (ut : A.submatrix e t = U) (i j) :
      |cross t i j| ≤ Real.sqrt 3 * A.toEuclideanLin.singularValues 1 := by
    have z := abs_cross_error_le_of_maximal_row_volume A e t (by decide) (ut ▸ rankU)
      (fun f g ↦ by rw [volume, volume]) i j
    change |cross t i j| ≤ _ at z; norm_num at z; exact z
  have pin (t : Fin 2 ↪ Fin 3) (ut : A.submatrix e t = U) :
      cross t = A - A.submatrix id t * V * A.submatrix e id := by
    dsimp only [cross]; rw [ut, pinv]
  have a : |cross g 1 2| = 2 := by
    rw [pin g u₁]; norm_num [A, V, g, Matrix.mul_apply, submatrix_apply, Fin.sum_univ_two]
  have b : |cross h 1 0| = 1 := by
    rw [pin h u₂]; norm_num [A, V, h, Matrix.mul_apply, submatrix_apply, Fin.sum_univ_two,
      Fin.succAboveOrderEmb, Fin.succAbove]
  exact ⟨a, b, a ▸ result g u₁ 1 2⟩

end RectCrossTests
