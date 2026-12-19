/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ContinuousTuranRectangleAlteration
import Mathlib.Tactic.NormNum

open Finset MetaMathlibExt

-- Independently check the three cells left after deleting a corner of a `2 × 2` grid.
example :
    let S := (univ : Finset (Fin 2 × Fin 2)).erase (1, 1)
    (¬ ∃ R C : Finset (Fin 2), R.card = 2 ∧ C.card = 2 ∧ R ×ˢ C ⊆ S) ∧
      (1 / 2 : ℝ) * (2 : ℝ) ^ ((2 : ℝ) - 2 / (2 + 1)) ≤ S.card := by
  dsimp only
  constructor
  · rintro ⟨R, C, hR, hC, hsub⟩
    have hRu : R = univ := eq_of_subset_of_card_le (subset_univ _) (by simpa using hR.ge)
    have hCu : C = univ := eq_of_subset_of_card_le (subset_univ _) (by simpa using hC.ge)
    have hmem : ((1, 1) : Fin 2 × Fin 2) ∈ R ×ˢ C := by simp [hRu, hCu]
    exact notMem_erase _ _ (hsub hmem)
  · have hcard : ((univ : Finset (Fin 2 × Fin 2)).erase (1, 1)).card = 3 := by
      simp [card_erase_of_mem]
    calc
      _ ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (2 : ℝ) := by
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)) (by norm_num)
      _ ≤ _ := by rw [hcard, Real.rpow_two]; norm_num

-- A client at the endpoint `n = 1` (so `r > n` and the lower bound is `1/2`).
example : ∃ S : Finset (Fin 1 × Fin 1),
    (¬ ∃ R C : Finset (Fin 1), R.card = 2 ∧ C.card = 2 ∧ R ×ˢ C ⊆ S) ∧
    (1 / 2 : ℝ) ≤ S.card := by
  simpa using exists_large_Jrr_free_cells (r := 2) (n := 1) (by decide) (by decide)
