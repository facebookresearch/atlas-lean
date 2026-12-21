/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.TwoSidedDiagonalFeasibility
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Matrix
open scoped MatrixOrder

namespace MathlibExtTest.Analysis.Matrix.TwoSidedDiagonalFeasibility

private abbrev M := Matrix (Fin 3) (Fin 2) ℝ
private def canReachOne (A : M) : Prop :=
  ∃ (l : Fin 3 → ℝ) (r : Fin 2 → ℝ), (∀ i, 0 < l i) ∧ (∀ j, 0 < r j) ∧
    let σ := (diagonal l * A * diagonal r).toEuclideanLin.singularValues
    σ 0 / σ 1 ≤ 1

-- Different row weights cancel the off-diagonal Gram entry. The all-zero third row is allowed.
private abbrev feasible : M := !![1, 1; 1, -2; 0, 0]

example : canReachOne feasible := by
  have hinj : Function.Injective feasible.mulVec := by
    intro x y h; have h₀ := congrFun h 0; have h₁ := congrFun h 1
    norm_num [feasible, mulVec, dotProduct, Fin.sum_univ_two] at h₀ h₁
    ext i; fin_cases i
    · change x 0 = y 0; linarith
    · change x 1 = y 1; linarith
  apply (feasible.two_sided_diagonal_scaling_feasible_iff hinj 1 le_rfl).mpr
  let x : Fin 3 → ℝ := ![2, 1, 7]
  let y : Fin 2 → ℝ := ![3, 6]
  have gram : feasibleᵀ * diagonal x * feasible = diagonal y := by
    ext i j; simp only [Matrix.mul_apply, transpose_apply]
    fin_cases i <;> fin_cases j <;> norm_num [feasible, x, y, Fin.sum_univ_succ, diagonal_apply]
  refine ⟨x, y, ?_, ?_, gram.ge, ?_⟩
  · intro i; fin_cases i <;> norm_num [x]
  · intro j; fin_cases j <;> norm_num [y]
  · rw [gram]; simp

-- At threshold one the weighted Gram matrix must be diagonal. Its off-diagonal entry here
-- equals the first row weight, so exact feasibility would contradict X ≥ I.
private abbrev infeasible : M := !![1, 1; 0, 1; 0, 0]

example : ¬canReachOne infeasible := by
  have hinj : Function.Injective infeasible.mulVec := by
    intro x y h; have h₀ := congrFun h 0; have h₁ := congrFun h 1
    norm_num [infeasible, mulVec, dotProduct, Fin.sum_univ_two] at h₀ h₁
    ext i; fin_cases i
    · change x 0 = y 0; linarith
    · change x 1 = y 1; linarith
  intro h
  obtain ⟨x, y, hx, _, lo, hi⟩ :=
    (infeasible.two_sided_diagonal_scaling_feasible_iff hinj 1 le_rfl).mp h
  simp only [one_pow, one_smul] at hi
  have off := congrArg (fun B : Matrix (Fin 2) (Fin 2) ℝ => B 0 1) (le_antisymm hi lo)
  simp only [Matrix.mul_apply, transpose_apply] at off
  norm_num [infeasible, Fin.sum_univ_succ, diagonal_apply] at off
  linarith [hx 0]

-- In the source's formulation there is no separate strict-positivity constraint on Y:
-- the upper inequality forces it, even if a row of A is zero.
example {m n : ℕ} (A : Matrix (Fin m) (Fin (n + 1)) ℝ) (ha : Function.Injective A.mulVec)
    (x : Fin m → ℝ) (y : Fin (n + 1) → ℝ) (γ : ℝ) (hx : ∀ i, 1 ≤ x i)
    (hi : Aᵀ * diagonal x * A ≤ γ ^ 2 • diagonal y) : ∀ j, 0 < y j := by
  have hpos : (Aᵀ * diagonal x * A).PosDef :=
    (Matrix.PosDef.diagonal (fun i => zero_lt_one.trans_le (hx i))).conjTranspose_mul_mul_same ha
  intro j
  have h := (Matrix.le_iff.mp hi).diag_nonneg (i := j)
  simp only [Matrix.sub_apply, Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul, sub_nonneg] at h
  by_contra! hj
  exact (hpos.diag_pos (i := j)).not_ge (h.trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hj))

end MathlibExtTest.Analysis.Matrix.TwoSidedDiagonalFeasibility
