/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.TridiagonalStochasticCpRank
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# A singular irreducible doubly stochastic tridiagonal of order three

The kernel vector is $(1,-2,1)$. Two independent nonnegative columns suffice; a nonsingular
principal minor rules out a single column.
-/

open Matrix Finset

namespace Matrix.TridiagonalCpRank.Examples

private noncomputable def A : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 3 : ℝ) • !![2, 1, 0; 1, 1, 1; 0, 1, 2]

private def D : Matrix (Fin 3) (Fin 2) ℝ := !![2, 0; 1, 1; 0, 2]

private noncomputable def B : Matrix (Fin 3) (Fin 2) ℝ := (Real.sqrt 6)⁻¹ • D

private lemma D_gram : D * Dᵀ = (6 : ℝ) • A := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [D, A, Matrix.mul_apply, Fin.sum_univ_two]

private lemma factor : B * Bᵀ = A := by
  have h : (Real.sqrt 6)⁻¹ * (Real.sqrt 6)⁻¹ * (6 : ℝ) = 1 := by
    rw [← _root_.mul_inv_rev, Real.mul_self_sqrt (by norm_num), inv_mul_cancel₀ (by norm_num)]
  rw [B, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, D_gram, smul_smul, h,
    one_smul]

example : ∀ i j, 0 ≤ B i j := by
  intro i j
  have h : 0 ≤ D i j := by fin_cases i <;> fin_cases j <;> norm_num [D]
  exact mul_nonneg (by positivity : 0 ≤ (Real.sqrt 6)⁻¹) h

private lemma semidefinite : A.PosSemidef := by
  rw [← factor, ← conjTranspose_eq_transpose_of_trivial]
  exact posSemidef_self_mul_conjTranspose B

private lemma stochastic : A ∈ doublyStochastic ℝ (Fin 3) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [A]
  · intro i; fin_cases i <;> norm_num [A, Fin.sum_univ_three]
  · intro j; fin_cases j <;> norm_num [A, Fin.sum_univ_three]

private lemma irreducible : A.IsIrreducible := by
  apply (isIrreducible_iff_exists_pow_pos (A := A) (mem_doublyStochastic.mp stochastic).1).2
  intro i j
  refine ⟨2, by omega, ?_⟩
  rw [pow_two, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> norm_num [A]

private lemma tridiagonal (i j : Fin 3) (h : i.val + 1 < j.val) : A i j = 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [A] at *

private lemma rank_two : A.rank = 2 := by
  apply le_antisymm
  · rw [← factor]; exact (B.rank_mul_le_left Bᵀ).trans B.rank_le_width
  · let f : Fin 2 → Fin 3 := ![0, 2]
    have hd : (A.submatrix f f).det ≠ 0 := by norm_num [det_fin_two, A, submatrix, f]
    have h := A.rank_submatrix_le f f
    rwa [rank_of_det_ne_zero hd, Fintype.card_fin] at h

example : A *ᵥ ![1, -2, 1] = 0 := by
  ext i
  fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, A]

example : IsLeast {r : ℕ | ∃ L : Matrix (Fin 3) (Fin r) ℝ, (∀ i j, 0 ≤ L i j) ∧ L * Lᵀ = A} 2 := by
  rw [← rank_two]
  exact (cp_rank_eq_rank A semidefinite irreducible stochastic tridiagonal).2.2

-- Off the stochastic slice, the two-column factor is already minimal and uses no square roots.
example : D * Dᵀ = !![4, 2, 0; 2, 2, 2; 0, 2, 4] ∧ (D * Dᵀ).rank = 2 := by
  constructor
  · rw [D_gram]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A]
  · rw [D_gram, rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (by norm_num))]
    exact rank_two

-- An isolated zero pivot contributes no column; it is not normalized by taking a reciprocal.
example : ∃ L : Matrix (Fin 1) (Fin 0) ℝ, L * Lᵀ = 0 := by
  have h := (exists_bidiagonal_gram (0 : Matrix (Fin 1) (Fin 1) ℝ) PosSemidef.zero
    (by simp) (fun i j e ↦ by omega)).2
  rw [rank_zero] at h
  obtain ⟨L, _, _, hL⟩ := h
  exact ⟨L, hL⟩

end Matrix.TridiagonalCpRank.Examples
