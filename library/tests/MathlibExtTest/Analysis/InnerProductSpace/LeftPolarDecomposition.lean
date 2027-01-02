/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.LeftPolarDecomposition

/-! # Tests for the left polar decomposition -/

open Module InnerProductSpace

/-- The orthonormal basis may have no elements. -/
example : ∃ P W : End ℂ (EuclideanSpace ℂ (Fin 0)), P.IsPositive ∧
    LinearMap.adjoint W * W = 1 ∧ W * LinearMap.adjoint W = 1 ∧ 0 = P * W :=
  LeftPolar.decomposition 0

/-- For the zero map on a complex line, unitarity forces the left factor to vanish. -/
example : ∃ W : End ℂ ℂ, LinearMap.adjoint W * W = 1 ∧ W * LinearMap.adjoint W = 1 ∧
    ∃ P : End ℂ ℂ, P.IsPositive ∧ P = 0 ∧ P * W = 0 := by
  obtain ⟨P, W, hP, h₁, h₂, h⟩ := LeftPolar.decomposition (0 : End ℂ ℂ)
  refine ⟨W, h₁, h₂, P, hP, ?_, h.symm⟩
  simpa only [mul_assoc, h₂, mul_one, zero_mul] using congrArg (· * LinearMap.adjoint W) h.symm

/-- A singular operator sends the second basis vector to the first and kills the first.
The unitary factor acts before the positive one. -/
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (b : OrthonormalBasis (Fin 2) ℂ H) :
    ∃ P W : End ℂ H, P.IsPositive ∧ LinearMap.adjoint W * W = 1 ∧
      W * LinearMap.adjoint W = 1 ∧ P (W (b 0)) = 0 ∧ P (W (b 1)) = b 0 := by
  let Z := (rankOne ℂ (b 0) (b 1)).toLinearMap
  obtain ⟨P, W, hP, h₁, h₂, h⟩ := LeftPolar.decomposition Z
  refine ⟨P, W, hP, h₁, h₂, ?_, ?_⟩
  · simpa [Z, b.inner_eq_ite] using LinearMap.congr_fun h.symm (b 0)
  · simpa [Z, b.inner_eq_ite] using LinearMap.congr_fun h.symm (b 1)
