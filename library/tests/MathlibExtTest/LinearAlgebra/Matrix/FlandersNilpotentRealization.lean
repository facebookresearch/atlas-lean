/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.FlandersNilpotentRealization
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Matrix
open MathlibExt.LinearAlgebra.Matrix.JordanNormalFormWanted (jordanBlock jordanBlock_apply)

namespace MathlibExtTest.LinearAlgebra.Matrix.FlandersNilpotentRealization

private abbrev p : Fin 4 → ℕ := ![3, 1, 1, 1]
private abbrev q : Fin 4 → ℕ := ![2, 2, 1, 0]

-- A single rectangular factor pair handles longer, shorter, equal, and unmatched blocks
-- simultaneously. Multiple occurrences of size one are distinct summands.
example {K : Type*} [Field K] :
    ∃ (A : Matrix (Σ i, Fin (p i)) (Σ i, Fin (q i)) K)
      (B : Matrix (Σ i, Fin (q i)) (Σ i, Fin (p i)) K),
      A * B = blockDiagonal' (fun i => jordanBlock (p i) (0 : K)) ∧
      B * A = blockDiagonal' (fun i => jordanBlock (q i) (0 : K)) := by
  have h (i : Fin 4) : p i ≤ q i + 1 ∧ q i ≤ p i + 1 := by fin_cases i <;> decide
  exact exists_mul_swap_of_nilpotent_jordan_blocks p q h (Equiv.refl _) (Equiv.refl _)
    _ _ (IsConj.refl _) (IsConj.refl _)

-- The prescribed representative is the *lower* shift, not the canonical upper Jordan block.
-- Transport through an actual independent change of basis on the two-dimensional side.
example : ∃ (A : Matrix (Fin 2) (Fin 1) ℚ) (B : Matrix (Fin 1) (Fin 2) ℚ),
    A * B = !![0, 0; 1, 0] ∧ B * A = 0 := by
  let e (n : ℕ) : (Σ _ : Unit, Fin n) ≃ Fin n := Equiv.uniqueSigma _
  have hJ (n : ℕ) : (blockDiagonal' (fun _ : Unit => jordanBlock n (0 : ℚ))).reindex
      (e n) (e n) = jordanBlock n 0 := by
    ext i j; change (blockDiagonal' (fun _ : Unit => jordanBlock n (0 : ℚ))) ⟨(), i⟩ ⟨(), j⟩ = _
    simp only [blockDiagonal'_apply_eq]
  let W : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 1, 0]
  have hW : W * W = 1 := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [W, Matrix.one_apply]
  let S : (Matrix (Fin 2) (Fin 2) ℚ)ˣ := ⟨W, W, hW, hW⟩
  apply exists_mul_swap_of_nilpotent_jordan_blocks (fun _ : Unit => 2) (fun _ => 1)
    (by decide) (e 2) (e 1)
  · rw [hJ]; refine ⟨S, ?_⟩
    change W * jordanBlock 2 (0 : ℚ) = !![0, 0; 1, 0] * W
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [W, Matrix.mul_apply, Fin.sum_univ_two, jordanBlock_apply]
  · rw [hJ, show jordanBlock 1 (0 : ℚ) = 0 by
      ext i j; fin_cases i; fin_cases j; simp [jordanBlock_apply]]

end MathlibExtTest.LinearAlgebra.Matrix.FlandersNilpotentRealization
