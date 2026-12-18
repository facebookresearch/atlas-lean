/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.ClassicalSplittings
import MathlibExt.LinearAlgebra.Matrix.SplittingIteration
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for stationary splitting iterations -/

public section

open Matrix Matrix.Splitting Function Filter
open scoped Matrix Topology

namespace SplittingIterationTest

private abbrev A : Matrix (Fin 2) (Fin 2) ℝ := !![2, 3; 5, 4]

private theorem diag_ne_zero : ∀ i, A i i ≠ 0 := by
  intro i
  fin_cases i <;> norm_num [A]

-- Distinct off-diagonal entries detect a transposed triangular part. A nonzero initial vector
-- and right-hand side distinguish both the iteration matrix and the affine term.
private abbrev b : Fin 2 → ℝ := ![7, 11]
private abbrev x : Fin 2 → ℝ := ![1, -1]

example : (jacobi A diag_ne_zero).step b x = ![5, 3 / 2] := by
  apply mulVec_injective_of_isUnit
    ((jacobi A diag_ne_zero).left.isUnit_iff_isUnit_det.mpr (jacobi A diag_ne_zero).isUnit_left_det)
  rw [left_mulVec_step]
  ext i
  fin_cases i <;> norm_num [jacobi, diagonal, diag, sub_apply, mulVec, dotProduct, Fin.sum_univ_two,
    A, b, x, of_apply, Matrix.vecHead, Matrix.vecTail]

-- The second component uses the newly updated first component in forward Gauss–Seidel.
example : (gaussSeidel A diag_ne_zero).step b x = ![5, -(7 / 2)] := by
  apply mulVec_injective_of_isUnit ((gaussSeidel A diag_ne_zero).left.isUnit_iff_isUnit_det.mpr
    (gaussSeidel A diag_ne_zero).isUnit_left_det)
  rw [left_mulVec_step]
  ext i
  fin_cases i <;> norm_num [gaussSeidel, lowerWithDiagonal, diag, sub_apply, mulVec, dotProduct,
    Fin.sum_univ_two, A, b, x, of_apply, Matrix.vecHead, Matrix.vecTail]

-- With weight two the new first component is 9, not 5. The second component must use 9.
example : (sor A diag_ne_zero 2 (by norm_num)).step b x = ![9, -16] := by
  let s := sor A diag_ne_zero 2 (by norm_num)
  apply mulVec_injective_of_isUnit (s.left.isUnit_iff_isUnit_det.mpr s.isUnit_left_det)
  rw [left_mulVec_step]
  ext i
  fin_cases i <;> norm_num [s, sor, lowerWithDiagonal, sub_apply, mulVec, dotProduct,
    Fin.sum_univ_two, A, b, x, of_apply, Matrix.vecHead, Matrix.vecTail]

-- At negative real weight the one-entry complex system has M = -i and N = -2i.
-- Using the absolute value of the weight instead gives M = i and N = 0.
example :
    let B : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ Complex.I
    let s := sor B (fun _ ↦ Complex.I_ne_zero) (-1) (by norm_num)
    s.left 0 0 = -Complex.I ∧ s.right 0 0 = -Complex.I - Complex.I := by
  constructor <;> norm_num [sor, lowerWithDiagonal, sub_apply, of_apply] <;>
    simp [div_eq_mul_inv]

-- The zero complex matrix admits a splitting with both sides equal to the identity. Every
-- starting vector is fixed for zero right-hand side, but none is fixed for a nonzero one.
private noncomputable def singular : (0 : Matrix (Fin 1) (Fin 1) ℂ).Splitting :=
  ⟨1, 1, by simp, by simp⟩

example (z : Fin 1 → ℂ) :
    IsFixedPt (singular.step 0) z ∧ ¬IsFixedPt (singular.step ![Complex.I]) z := by
  constructor
  · apply (singular.isFixedPt_iff_residual_eq_zero 0 z).mpr
    simp
  · rw [singular.isFixedPt_iff_residual_eq_zero]
    simp [funext_iff, Complex.I_ne_zero]

/-- When `N = 0`, each sweep returns `M⁻¹ b`, regardless of the starting vector. Here
`M = A = I` and `b = [i]`, so all iterates after the first sweep and their limit equal `b`. -/
theorem limit_after_one_step {u : ℕ → Fin 1 → ℂ} {z : Fin 1 → ℂ}
    (hu : ∀ k, u (k + 1) = ![Complex.I]) (hz : Tendsto u atTop (𝓝 z)) : z = ![Complex.I] := by
  let s : (1 : Matrix (Fin 1) (Fin 1) ℂ).Splitting := ⟨1, 0, by simp, by simp⟩
  have h := mulVec_eq_of_tendsto_splittingStep s.sub_eq.symm s.isUnit_left_det
    (b := ![Complex.I]) (u := u) (x := z) (fun k ↦ by simpa [splittingStep, s] using hu k) hz
  simpa using h

end SplittingIterationTest
