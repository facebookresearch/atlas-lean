/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.MatrixFactorization.SparseDictionaryChangeOfVariables
import Mathlib.Tactic.NormNum

/-! # Tests for the change of variables to coefficient coordinates in ER-SpUD -/

open Matrix Cslib.MachineLearning.MatrixFactorization

-- With `A = !![2, 1; 0, 1]` (determinant `2`) and `r = (1, 0)`, the vector `w = (1, 0)` satisfies
-- `r ⬝ᵥ w = 1`, `b = A⁻¹ r` is `(1/2, 0)` (as `A b = r`), and `z = Aᵀ w = (2, 1)` satisfies
-- `b ⬝ᵥ z = 1`.
example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 0, 1]
    let w : Fin 2 → ℝ := ![1, 0]
    ![1, 0] ⬝ᵥ w = 1 ∧ Aᵀ *ᵥ w = ![2, 1] ∧ A *ᵥ ![1 / 2, 0] = ![1, 0] ∧
      ![1 / 2, 0] ⬝ᵥ (Aᵀ *ᵥ w) = 1 := by
  intro A w
  have hz : Aᵀ *ᵥ w = ![2, 1] := by
    ext i
    fin_cases i <;> simp [A, w, mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨?_, hz, ?_, ?_⟩
  · simp [w, dotProduct, Fin.sum_univ_two]
  · ext i
    fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two]
  · rw [hz]
    norm_num [dotProduct, Fin.sum_univ_two]

-- The identity `w ᵥ* (A * X) = (Aᵀ *ᵥ w) ᵥ* X` holds for every `w`, not only on the hyperplane.
example (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : IsUnit A.det) (X : Matrix (Fin 2) (Fin 3) ℝ)
    (r w : Fin 2 → ℝ) (hr : r ≠ 0) : w ᵥ* (A * X) = (Aᵀ *ᵥ w) ᵥ* X :=
  (bijOn_transpose_mulVec_and_isMinOn_iff (by norm_num) (by norm_num) A hA X r hr).2.1 w

-- A minimizer on the first hyperplane gives a minimizer on the second.
example (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : IsUnit A.det) (X : Matrix (Fin 2) (Fin 3) ℝ)
    (r w : Fin 2 → ℝ) (hr : r ≠ 0)
    (hw : IsMinOn (fun w => ∑ j, |(w ᵥ* (A * X)) j|) {w | r ⬝ᵥ w = 1} w) :
    IsMinOn (fun z => ∑ j, |(z ᵥ* X) j|) {z | (A⁻¹ *ᵥ r) ⬝ᵥ z = 1} (Aᵀ *ᵥ w) :=
  ((bijOn_transpose_mulVec_and_isMinOn_iff (by norm_num) (by norm_num) A hA X r hr).2.2 w).1 hw

-- For `r = 0` both hyperplanes are empty, which is why the theorem does not need `r ≠ 0`.
example (w : Fin 2 → ℝ) : ¬ ((0 : Fin 2 → ℝ) ⬝ᵥ w = 1) := by
  simp
