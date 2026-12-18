/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.Algebraic.RankMethodBarrier

/-! Public API tests for the tensor rank-method barrier. -/

open Cslib.Complexity.Algebraic.MatrixMultiplicationExponent
open Cslib.Complexity.Algebraic.RankMethodBarrier

private abbrev Tensor := TrilinearTensor ℚ (Fin 9) (Fin 9) (Fin 9)
private abbrev Row := Fin 9 × Fin 9
private abbrev Col := Fin 9 × Fin 9 × Bool

-- Pad a flattening by zero rows and repeat its columns. The ambient dimensions are 81 × 162,
-- so the bound of 72 is smaller than either ambient dimension.
private noncomputable def flattening : Tensor →ₗ[ℚ] Matrix Row Col ℚ :=
  { toFun := fun t ↦ Matrix.of fun i j ↦ if i.2 = 0 then
      trilinearTensorCoefficients ℚ (Fin 9) (Fin 9) (Fin 9) t i.1 j.1 j.2.1 else 0
    map_add' := by
      intro x y
      apply Matrix.ext
      intro i j
      by_cases hi : i.2 = 0 <;> simp [hi]
    map_smul' := by
      intro c x
      apply Matrix.ext
      intro i j
      by_cases hi : i.2 = 0 <;> simp [hi] }

private theorem pure_flattening_rank (t : RankOneTrilinearTerm ℚ (Fin 9) (Fin 9) (Fin 9)) :
    (flattening t.tensor).rank ≤ 1 := by
  let u : Row → ℚ := fun i ↦ if i.2 = 0 then t.left i.1 else 0
  let v : Col → ℚ := fun j ↦ t.middle j.1 * t.right j.2.1
  have h : flattening t.tensor = Matrix.vecMulVec u v := by
    apply Matrix.ext
    intro i j
    by_cases hi : i.2 = 0 <;>
      simp [flattening, RankOneTrilinearTerm.tensor, Matrix.vecMulVec, u, v, hi, mul_assoc]
  rw [h]
  exact Matrix.rank_vecMulVec_le u v

private noncomputable def diagonalTensor : Tensor :=
  (trilinearTensorCoefficients ℚ (Fin 9) (Fin 9) (Fin 9)).symm
    (fun a b c ↦ if a = b ∧ c = 0 then 1 else 0)

private theorem diagonal_flattening_rank_ge : 9 ≤ (flattening diagonalTensor).rank := by
  let row : Fin 9 → Row := fun i ↦ (i, 0)
  let col : Fin 9 → Col := fun j ↦ (j, 0, false)
  have h : (flattening diagonalTensor).submatrix row col = 1 := by
    apply Matrix.ext
    intro i j
    simp [flattening, diagonalTensor, row, col, Matrix.one_apply]
  have hsub := Matrix.rank_submatrix_le (flattening diagonalTensor) row col
  rw [h, Matrix.rank_one] at hsub
  simpa using hsub

example : (flattening diagonalTensor).rank ≤ 72 := by
  simpa using trilinear_rank_le_of_pure_rank_le flattening 1 pure_flattening_rank diagonalTensor

example : 9 ≤ tensorRank diagonalTensor := by
  exact diagonal_flattening_rank_ge.trans
    (by simpa using rank_le_mul_tensorRank flattening 1 pure_flattening_rank diagonalTensor)

example (L : ((Fin 4 → Fin 5) → ℚ) →ₗ[ℚ] Matrix (Fin 20) (Fin 21) ℚ)
    (h : ∀ u : Fin 4 → Fin 5 → ℚ, (L fun x ↦ ∏ b, u b (x b)).rank ≤ 0)
    (T : (Fin 4 → Fin 5) → ℚ) : (L T).rank = 0 := by
  have hT := rank_le_of_pure_rank_le L 0 h T
  simpa using hT
