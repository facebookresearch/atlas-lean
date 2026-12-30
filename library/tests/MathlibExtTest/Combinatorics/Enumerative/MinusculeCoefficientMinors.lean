/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.MinusculeCoefficientMinors
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! # Nonconsecutive minors of the minuscule coefficient matrix -/

open MetaMathlibExt Polynomial

private noncomputable abbrev N : Matrix ℕ ℕ ℝ :=
  Matrix.of fun i j => ((minusculePolynomialA (i + 1)).coeff (j + 1) : ℝ)

private def rows (a : ℕ) : Fin 3 → ℕ := ![a, a + 2, a + 3]
private def cols (b : ℕ) : Fin 3 → ℕ := ![b, b + 1, b + 3]

-- Neither the row selection nor the column selection has to be consecutive.
example (a b : ℕ) : 0 ≤ (N.submatrix (rows a) (cols b)).det := by
  apply minusculePolynomialA_coeffMatrix_hasNonnegativeMinors
  · apply Fin.strictMono_iff_lt_succ.mpr; intro i; fin_cases i <;> simp [rows]
  · apply Fin.strictMono_iff_lt_succ.mpr; intro i; fin_cases i <;> simp [cols]

-- Rows N₃, N₅, N₆ and powers 1, 2, 4 give a positive determinant, even though
-- the upper-right corner of this minor is zero.
example : (N.submatrix (rows 2) (cols 0)).det = 692608 := by
  rw [Matrix.det_fin_three]
  norm_num [N, Matrix.submatrix_apply, rows, cols, minusculePolynomialA,
    Polynomial.finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Nat.choose]

-- The conclusion is nonnegativity, not strict positivity: row N₁ is identically zero.
-- Taking rows N₁, N₅, N₆ leaves every selected column nonzero.
example : (N.submatrix ![0, 4, 5] (cols 0)).det = 0 := by
  apply Matrix.det_eq_zero_of_row_eq_zero (0 : Fin 3); intro j
  change ((minusculePolynomialA 1).coeff (cols 0 j + 1) : ℝ) = 0
  rw [minusculePolynomialA_one]; simp
