/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.OversampledColumnSubset
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Oversampling a design with a dominant column -/

open Matrix Matrix.EckartYoungFrobenius

namespace OversampledColumnTests

private abbrev A : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![5, 1, 1]
private abbrev C (S : Finset (Fin 3)) := A.submatrix id (fun j : S ↦ (j : Fin 3))
private noncomputable abbrev err (S : Finset (Fin 3)) := frobSq (A - C S * (C S).moorePenrose * A)

private lemma entry_le (M : Matrix (Fin 3) (Fin 3) ℝ) : (M 0 0) ^ 2 ≤ frobSq M := by
  calc
    _ ≤ ∑ j, (M 0 j) ^ 2 := Finset.single_le_sum (f := fun j ↦ (M 0 j) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ 0)
    _ ≤ _ := Finset.single_le_sum (f := fun i ↦ ∑ j, (M i j) ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ 0)

-- The rank-one competitor keeps the 5, leaving squared error 2. With r=2 and k=1 the
-- factor is 3/2. Any pair omitting column 0 would miss the entry 5 and have error ≥25.
example : ∃ S : Finset (Fin 3), S.card = 2 ∧ 0 ∈ S ∧ err S ≤ 3 := by
  let B : Matrix (Fin 3) (Fin 3) ℝ := vecMulVec ![5, 0, 0] ![1, 0, 0]
  have competitor : frobSq (A - B) = 2 := by
    norm_num [frobSq, A, B, vecMulVec, diagonal, Fin.sum_univ_three]
  have tail := singularTailSq_le_frobSq_sub A B (rank_vecMulVec_le _ _)
  rw [competitor] at tail
  have full : A.rank = 3 := by
    rw [rank_of_det_ne_zero (by norm_num [A, det_fin_three, diagonal]), Fintype.card_fin]
  obtain ⟨S, card, fit⟩ := exists_column_subset_frobSq_le A (k := 1) (r := 2) (by decide) (by omega)
  change err S ≤ _ at fit
  have good : err S ≤ 3 := by norm_num at fit; linarith
  refine ⟨S, card, ?_, good⟩
  by_contra miss
  have zeros (j : S) : C S 0 j = 0 := diagonal_apply_ne _ (by
    intro eq; apply miss; change (0 : Fin 3) = j.val at eq; rw [eq]; exact j.prop)
  have bad : (A - C S * (C S).moorePenrose * A) 0 0 = 5 := by
    have h₀ : A 0 0 = 5 := by norm_num [A, diagonal]
    rw [Matrix.mul_assoc]; change A 0 0 - (C S * ((C S).moorePenrose * A)) 0 0 = 5
    simp only [h₀, Matrix.mul_apply, zeros, zero_mul, Finset.sum_const_zero, sub_zero]
  have lb := entry_le (A - C S * (C S).moorePenrose * A)
  change _ ≤ err S at lb; rw [bad] at lb; linarith

-- The derived zero target rank still chooses exactly zero columns when r=0.
example {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    ∃ S : Finset (Fin n), S = ∅ ∧ let B := M.submatrix id (fun j : S ↦ (j : Fin n))
      frobSq (M - B * B.moorePenrose * M) ≤ singularTailSq M 0 := by
  obtain ⟨S, card, fit⟩ := exists_column_subset_frobSq_le M (k := 0) (r := 0) le_rfl (Nat.zero_le _)
  exact ⟨S, Finset.card_eq_zero.mp card, by simpa using fit⟩

end OversampledColumnTests
