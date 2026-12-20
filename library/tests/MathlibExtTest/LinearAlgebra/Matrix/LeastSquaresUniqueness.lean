/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.LeastSquaresUniqueness
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.NormNum

/-! # Tests for uniqueness via the Gram matrix -/

open Matrix

-- With a genuinely complex column, transpose alone would give zero instead of two.
example (b : EuclideanSpace ℂ (Fin 2)) :
    let A : Matrix (Fin 2) (Fin 1) ℂ := !![1; Complex.I]
    ∃! x : EuclideanSpace ℂ (Fin 1), ∀ z, ‖b - A.toEuclideanLin x‖ ≤ ‖b - A.toEuclideanLin z‖ := by
  intro A
  apply (A.existsUnique_leastSquares_iff_isUnit_gram b).mpr
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_fin_one]
  norm_num [A, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, Complex.star_def]

-- Duplicated columns give nonuniqueness even when b = 0 and the system is consistent.
example :
    let A : Matrix (Fin 1) (Fin 2) ℝ := !![1, 1]
    ¬ ∃! x : EuclideanSpace ℝ (Fin 2), ∀ z, ‖0 - A.toEuclideanLin x‖ ≤ ‖0 - A.toEuclideanLin z‖ := by
  intro A
  rw [A.existsUnique_leastSquares_iff_isUnit_gram, isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  norm_num [A, det_fin_two, Matrix.mul_apply, conjTranspose_apply]

-- A design with no columns has a single coefficient vector.
example {m : Type*} [Fintype m] (A : Matrix m (Fin 0) ℂ) (b : EuclideanSpace ℂ m) :
    ∃! x : EuclideanSpace ℂ (Fin 0), ∀ z, ‖b - A.toEuclideanLin x‖ ≤ ‖b - A.toEuclideanLin z‖ := by
  apply (A.existsUnique_leastSquares_iff_isUnit_gram b).mpr
  rw [Subsingleton.elim (Aᴴ * A) 1]
  exact isUnit_one
