/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.HermitianRankKNumericalRange
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tests for Hermitian rank-$k$ scalar compressions -/

open Matrix

namespace RankKExamples
open Polynomial

private abbrev D (d : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  diagonal fun i ↦ (d i : ℂ)
private lemma dHerm (d : Fin 4 → ℝ) : (D d).IsHermitian :=
  isHermitian_diagonal_iff.mpr fun i ↦ by simp [isSelfAdjoint_iff]

-- Compute the descending spectrum independently from the four characteristic roots.
private lemma dEig (d : Fin 4 → ℝ) (hd : Antitone d) : (dHerm d).eigenvalues₀ = d := by
  apply List.ofFn_inj.mp
  rw [← (dHerm d).sort_roots_charpoly_eq_eigenvalues₀, D, charpoly_diagonal,
    Polynomial.roots_prod]
  · simp_rw [Polynomial.roots_X_sub_C]
    rw [Multiset.bind_singleton, Multiset.map_map, Fin.univ_val_map, Multiset.coe_sort]
    change (List.ofFn d).mergeSort _ = List.ofFn d
    apply List.mergeSort_of_pairwise
    simpa only [decide_eq_true_eq, ← List.sortedGE_iff_pairwise] using hd.sortedGE_ofFn
  · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero _

private abbrev distinct : Fin 4 → ℝ := ![6, 4, 2, 0]
private abbrev repeated : Fin 4 → ℝ := ![6, 3, 3, 0]
private lemma distinct_desc : Antitone distinct := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num [distinct] at *
private lemma repeated_desc : Antitone repeated := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num [repeated] at *

-- Columns of U use the coordinate pairs (0,3) and (1,2); W averages within each pair.
private def U : Matrix (Fin 4) (Fin 2) ℂ := !![1, 0; 0, 1; 0, 1; 1, 0]
private noncomputable def W : Matrix (Fin 2) (Fin 4) ℂ := !![1 / 2, 0, 0, 1 / 2; 0, 1 / 2, 1 / 2, 0]
private noncomputable abbrev P := U * W

private lemma WU : W * U = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [W, U, Matrix.mul_apply, Fin.sum_univ_four]

private lemma rank_P : P.rank = 2 := by
  have hId : (W * P) * U = 1 := by
    change W * (U * W) * U = 1
    rw [← Matrix.mul_assoc, WU, Matrix.one_mul, WU]
  apply le_antisymm
  · exact (Matrix.rank_mul_le_left ..).trans (by simpa using Matrix.rank_le_card_width U)
  · calc
      2 = (1 : Matrix (Fin 2) (Fin 2) ℂ).rank := by simp
      _ = ((W * P) * U).rank := congrArg Matrix.rank hId.symm
      _ ≤ (W * P).rank := Matrix.rank_mul_le_left ..
      _ ≤ P.rank := Matrix.rank_mul_le_right ..

private lemma compression_three : P * D distinct * P = (3 : ℂ) • P := by
  have h : W * D distinct * U = (3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [W, U, D, distinct, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_four]
  change U * W * D distinct * (U * W) = (3 : ℂ) • (U * W)
  calc
    _ = U * (W * D distinct * U) * W := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

-- The scalar 3 is not an eigenvalue of this matrix, but is a genuine rank-two compression.
example : P.IsHermitian ∧ P * P = P ∧ P.rank = 2 ∧ P * D distinct * P = (3 : ℂ) • P := by
  refine ⟨?_, ?_, rank_P, compression_three⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [P, W, U, Matrix.mul_apply, Fin.sum_univ_two]
  · change U * W * (U * W) = U * W
    calc
      _ = U * (W * U) * W := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [WU, Matrix.mul_one]

private abbrev HasScalar (d : Fin 4 → ℝ) (k : ℕ) (t : ℝ) :=
  ∃ P : Matrix (Fin 4) (Fin 4) ℂ, P.IsHermitian ∧ P * P = P ∧ P.rank = k ∧
    P * D d * P = (t : ℂ) • P

-- In rank two the two middle endpoints are both attained, not just the interior values.
example (t : ℝ) : HasScalar distinct 2 t ↔ 2 ≤ t ∧ t ≤ 4 := by
  have h := Matrix.IsHermitian.exists_rank_projection_compression_iff (dHerm distinct)
    (k := 2) (by norm_num) (by simp) t
  rw [dEig distinct distinct_desc] at h
  exact h

-- For rank three in order four, distinct middle eigenvalues give an empty range.
example (t : ℝ) : ¬ HasScalar distinct 3 t := by
  have h := Matrix.IsHermitian.exists_rank_projection_compression_iff (dHerm distinct)
    (k := 3) (by norm_num) (by simp) t
  rw [dEig distinct distinct_desc] at h
  intro he
  obtain ⟨lo, hi⟩ := h.mp he
  change 4 ≤ t at lo
  change t ≤ 2 at hi
  linarith

-- With repeated middle eigenvalues, the same large rank gives a singleton instead.
example (t : ℝ) : HasScalar repeated 3 t ↔ t = 3 := by
  have h := Matrix.IsHermitian.exists_rank_projection_compression_iff (dHerm repeated)
    (k := 3) (by norm_num) (by simp) t
  rw [dEig repeated repeated_desc] at h
  change HasScalar repeated 3 t ↔ 3 ≤ t ∧ t ≤ 3 at h
  exact h.trans ⟨fun p ↦ le_antisymm p.2 p.1, fun ht ↦ by rw [ht]; exact ⟨le_rfl, le_rfl⟩⟩

end RankKExamples
