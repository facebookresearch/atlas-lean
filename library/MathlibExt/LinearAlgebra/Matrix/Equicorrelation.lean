/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic

/-! # A matrix with constant off-diagonal entries and unit diagonal -/

@[expose] public section

namespace RandomPolynomial

/-- On a decidable index type the equicorrelation matrix has ones on its diagonal and `r` at
all other entries. It is a correlation matrix in particular when `0 ≤ r ≤ 1`.

Sources:
Duong, Tran and Han, arXiv:1708.01672v3, §3.1, (10) before binomial weighting. -/
def equicorrelationMatrix (ι : Type*) [DecidableEq ι] (r : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else r

/-- At `r = 0` the equicorrelation matrix is the identity. -/
@[simp] theorem equicorrelationMatrix_zero (ι : Type*) [DecidableEq ι] :
    equicorrelationMatrix ι 0 = 1 := by
  ext i j
  simp [equicorrelationMatrix, Matrix.one_apply]

/-- At `r = 1` every entry of the equicorrelation matrix is one. -/
@[simp] theorem equicorrelationMatrix_one (ι : Type*) [DecidableEq ι] :
    equicorrelationMatrix ι 1 = Matrix.of fun _ _ ↦ 1 := by
  ext i j
  simp [equicorrelationMatrix]

end RandomPolynomial
