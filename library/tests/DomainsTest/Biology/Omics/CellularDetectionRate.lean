/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.CellularDetectionRate
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Domains.Biology.Omics.CellularDetectionRate

private def measurements : Matrix (Fin 3) (Fin 4) ℝ :=
  !![0, 1, 2, 3; 0, 0, 0, 0; 1, 2, 3, 4]

-- At threshold 1, only 2 and 3 are detected in the first row. The tie at 1 does not count.
private theorem first_cell_rate :
    cellularDetectionRate measurements 1 (by decide) 0 = 1 / 2 := by
  rw [cellularDetectionRate_eq_indicator_average]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [measurements]

-- All four measurements equal the zero threshold, so none are detected.
example : cellularDetectionRate measurements 0 (by decide) 1 = 0 := by
  apply cellularDetectionRate_eq_zero_of_forall_le
  intro g
  fin_cases g <;> norm_num [measurements]

-- At threshold zero, all four entries of (1, 2, 3, 4) contribute 1, giving 4 / 4.
example : cellularDetectionRate measurements 0 (by decide) 2 = 1 := by
  rw [cellularDetectionRate_eq_indicator_average]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [measurements]

-- The full-detection lemma gives the same result to a client that checks each entry.
example : cellularDetectionRate measurements 0 (by decide) 2 = 1 := by
  apply cellularDetectionRate_eq_one_of_forall_lt
  intro g
  fin_cases g <;> norm_num [measurements]

-- A design shared by both hurdle components: column 0 is the intercept and column 1 is CDR.
-- In particular the same threshold applies to the first and second rows.
example :
    let X : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦
      if j = 0 then 1 else cellularDetectionRate measurements 1 (by decide) i
    X 0 1 = 1 / 2 ∧ X 1 1 = 0 ∧ ∀ i, X i 1 ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp only
  simp only [Matrix.of_apply, show (1 : Fin 2) ≠ 0 by decide, ite_false]
  have second_cell_rate : cellularDetectionRate measurements 1 (by decide) 1 = 0 := by
    rw [cellularDetectionRate_eq_indicator_average]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num [measurements]
  exact ⟨first_cell_rate, second_cell_rate,
    fun i ↦ cellularDetectionRate_mem_Icc (threshold := 1) (i := i) (by decide)⟩
