/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.ColumnSpaceProjectorGram
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Tests for the inverse-Gram column space projector -/

open Matrix

-- The complex line spanned by (1, i) has conjugate off-diagonal projector entries.
example :
    let A : Matrix (Fin 2) (Fin 1) ℂ := !![1; Complex.I]
    A.toEuclideanLin.range.starProjection.toLinearMap =
      ((2 : ℂ)⁻¹ • !![1, -Complex.I; Complex.I, 1]).toEuclideanLin := by
  intro A
  have h : IsUnit (Aᴴ * A) := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_fin_one]
    norm_num [A, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, Complex.star_def]
  rw [A.starProjection_range_eq_gramInverse h]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [A, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, Complex.star_def,
      inv_subsingleton, Ring.inverse_eq_inv, diagonal_apply] <;> ring_nf
  norm_num

-- With no columns the formula yields the zero operator, not the identity on the ambient space.
example {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m (Fin 0) ℝ) :
    A.toEuclideanLin.range.starProjection.toLinearMap = 0 := by
  have h : IsUnit (Aᴴ * A) := Subsingleton.elim (Aᴴ * A) 1 ▸ isUnit_one
  rw [A.starProjection_range_eq_gramInverse h]
  have hz : A * (Aᴴ * A)⁻¹ * Aᴴ = 0 := by ext; simp [Matrix.mul_apply]
  rw [hz, map_zero]
