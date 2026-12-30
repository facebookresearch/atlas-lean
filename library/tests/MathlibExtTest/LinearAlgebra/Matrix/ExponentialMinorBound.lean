/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.ExponentialMinorBound
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.NormNum

/-! # Tests for the exponential bound on integer minors -/

open Matrix Real

/-- With no rows, the empty minor has determinant one and the entry sum is zero. -/
example (A : Matrix (Fin 0) (Fin 1) ℤ) :
    (A.submatrix id Fin.succ).det = 1 ∧
    |((A.submatrix id Fin.succ).det : ℝ)| ≤ exp (0 / exp 1) := by
  refine ⟨det_fin_zero, ?_⟩
  simpa only [Finset.univ_eq_empty, Finset.sum_empty] using
    abs_det_submatrix_le_exp_sum_abs (by decide) A (k := 0) (by decide) strictMono_id
      Fin.strictMono_succ

/-- Skip the middle row and column: the determinant is $-4$, but the sum counts all entries. -/
example : (4 : ℝ) ≤ exp (10 / exp 1) := by
  let A : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, -2; 0, -3, 0; 0, 0, -4]
  let f := (1 : Fin 3).succAbove
  have h := abs_det_submatrix_le_exp_sum_abs (by decide) A (k := 2) (by decide)
    (Fin.strictMono_succAbove 1) (Fin.strictMono_succAbove 1)
  have hd : (A.submatrix f f).det = -4 := by rw [det_fin_two]; decide
  rw [hd] at h
  norm_num [A, Fin.sum_univ_succ] at h
  exact h
