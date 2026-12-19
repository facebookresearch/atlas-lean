/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.Filter.Extr
public import Mathlib.Basic.Real.Basic

/-! # The ridge smoother and generalized cross-validation -/

@[expose] public section

namespace RidgeRegression

open Matrix

variable {m q : Type*} [Fintype m] [Fintype q] [DecidableEq q]

/-- For a finite real design `X` and real `t`, the smoother is
`X (Xᵀ X + t I)⁻¹ Xᵀ`. The inverse is zero on singular matrices. The usual ridge smoother
uses `t > 0`; at zero and with invertible Gram matrix this is the ordinary fitted projection.

Sources: Chen, Ren, Zhang and Zhang, *A Two-Stage Penalized Least Squares Method for Constructing
Large Systems of Structural Equations*, JMLR 19 (2018), §4.1, following (6). -/
noncomputable def smoother (X : Matrix m q ℝ) (t : ℝ) : Matrix m m ℝ :=
  X * (Xᵀ * X + t • 1)⁻¹ * Xᵀ

/-- For finite real data `X, y`, the GCV tuning set consists of positive `t` minimizing
`‖y − Pₜ y‖₂² / (n − tr Pₜ)²` over all positive tuning parameters, where `Pₜ` is the ridge
smoother and `n` is the number of rows. No minimizer is chosen or assumed to exist. At a zero
denominator Lean takes the quotient to be zero (in particular for an empty sample).

Sources: Chen, Ren, Zhang and Zhang, JMLR 19 (2018), §4.2, displayed GCV criterion. -/
noncomputable def gcvTuning (X : Matrix m q ℝ) (y : m → ℝ) : Set ℝ :=
  {t | 0 < t ∧ IsMinOn (fun u => let P := smoother X u
    let r := y - P *ᵥ y
    (r ⬝ᵥ r) / ((Fintype.card m : ℝ) - P.trace) ^ 2) (Set.Ioi 0) t}

/-- For a finite real design with invertible Gram matrix, the zero-tuning smoother fixes
all exactly fitted responses `X b`.

Sources: derived here from the smoother following (6) in Chen, Ren, Zhang and Zhang,
JMLR 19 (2018), §4.1. -/
theorem smoother_zero_fit {X : Matrix m q ℝ} (hX : IsUnit (Xᵀ * X)) (b : q → ℝ) :
    smoother X 0 *ᵥ (X *ᵥ b) = X *ᵥ b := by
  simp only [smoother, zero_smul, add_zero, mulVec_mulVec]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hX),
    Matrix.mul_one]

end RidgeRegression
