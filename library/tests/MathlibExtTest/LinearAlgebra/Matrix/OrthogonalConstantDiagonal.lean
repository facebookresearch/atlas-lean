/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.OrthogonalConstantDiagonal
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Tests for orthogonal similarity to a constant diagonal -/

open Matrix

-- The input is neither symmetric nor trace zero. The orthogonal conjugate must have
-- diagonal (1,1), and the two off-diagonal entries must have product 4, by its determinant.
example : let A : Matrix (Fin 2) (Fin 2) ℝ := !![3, 4; 0, -1]
    ∃ U : Matrix (Fin 2) (Fin 2) ℝ, U ∈ orthogonalGroup (Fin 2) ℝ ∧
      let B := Uᵀ * A * U
      B 0 0 = 1 ∧ B 1 1 = 1 ∧ B 0 1 * B 1 0 = 4 := by
  intro A
  obtain ⟨U, hU, h⟩ := exists_orthogonal_conj_const_diagonal A
  let B := Uᵀ * A * U
  have tr : A.trace = 2 := by norm_num [A, Matrix.trace, Fin.sum_univ_two]
  have hd (i) : B i i = 1 := by simpa [B, tr] using h i
  have du := congrArg Matrix.det ((mem_orthogonalGroup_iff' (Fin 2) ℝ).mp hU)
  simp only [det_mul, det_transpose, det_one] at du
  have da : A.det = -3 := by norm_num [A, det_fin_two]
  have db : B.det = -3 := by
    simp only [B, det_mul, det_transpose, da]; linear_combination -3 * du
  refine ⟨U, hU, hd 0, hd 1, ?_⟩
  change B 0 1 * B 1 0 = 4
  rw [det_fin_two, hd, hd] at db; linarith

-- A traceless symmetric input can have a nonzero spectrum; only the diagonal is zeroed.
example (A : Matrix (Fin 3) (Fin 3) ℝ) (hs : A.IsSymm) (ht : A.trace = 0) :
    ∃ U : Matrix (Fin 3) (Fin 3) ℝ, U ∈ orthogonalGroup (Fin 3) ℝ ∧
      (Uᵀ * A * U).IsSymm ∧ ∀ i, (Uᵀ * A * U) i i = 0 := by
  obtain ⟨U, hU, h⟩ := exists_orthogonal_conj_const_diagonal A
  exact ⟨U, hU, by show (Uᵀ * A * U)ᵀ = _; simp [transpose_mul, hs.eq, Matrix.mul_assoc],
    by simpa [ht] using h⟩

-- In dimension one the trace average is the original entry.
example (A : Matrix (Fin 1) (Fin 1) ℝ) :
    ∃ U : Matrix (Fin 1) (Fin 1) ℝ, U ∈ orthogonalGroup (Fin 1) ℝ ∧ (Uᵀ * A * U) 0 0 = A 0 0 := by
  obtain ⟨U, hU, h⟩ := exists_orthogonal_conj_const_diagonal A
  exact ⟨U, hU, by simpa [Matrix.trace] using h 0⟩
