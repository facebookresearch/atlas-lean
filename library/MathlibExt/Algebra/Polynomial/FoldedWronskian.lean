/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Polynomial.Wronskian
public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-! # Folded Wronskians of univariate polynomials -/

@[expose] public section

namespace Polynomial

variable {F : Type*} [Field F] {r : ℕ}

-- The determinant is taken over the polynomial ring, not after evaluating at a field element.
noncomputable def foldedWronskian (γ : Fˣ) (f : Fin r → F[X]) : F[X] :=
  Matrix.det fun i j : Fin r => (f j).comp (C ((γ : F) ^ (i : ℕ)) * X)

-- A scalar dependence persists under each substitution, hence also in the columns.
theorem linearIndependent_of_foldedWronskian_ne_zero (γ : Fˣ) (f : Fin r → F[X])
    (h : foldedWronskian γ f ≠ 0) : LinearIndependent F f := by
  let L : F[X] →ₗ[F] (Fin r → F[X]) := LinearMap.pi fun i =>
    (aeval (C ((γ : F) ^ (i : ℕ)) * X)).toLinearMap
  apply LinearIndependent.of_comp L
  exact LinearIndependent.restrict_scalars' F (Matrix.linearIndependent_cols_of_det_ne_zero h)

-- Successive derivatives likewise preserve every scalar dependence of the original family.
theorem linearIndependent_of_polynomialWronskian_ne_zero (f : Fin r → F[X])
    (h : MetaMathlibExt.polynomialWronskian f ≠ 0) : LinearIndependent F f := by
  let L : F[X] →ₗ[F] (Fin r → F[X]) := LinearMap.pi fun i =>
    (Finsupp.lapply (i : ℕ)).comp (derivativeFinsupp (R := F))
  apply LinearIndependent.of_comp L
  exact LinearIndependent.restrict_scalars' F (Matrix.linearIndependent_rows_of_det_ne_zero h)

end Polynomial
