/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.PreconditionedConjugateGradient

/-! Tests for the split iteration and the spectrum of the left-preconditioned matrix. -/

open Matrix Polynomial
open MathlibExt.LinearAlgebra.Matrix.ConjugateGradient

variable {n : ℕ} (hn : 0 < n) {A M : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hM : M.PosDef)

-- At a zero start the first search direction uses M⁻¹, not the original residual b.
example (b : Fin n → ℝ) :
    let R := ((Matrix.cholesky_factorization M).1 hM).choose
    let C := R⁻¹ᵀ
    let z := M⁻¹ *ᵥ b
    (iterate (C * A * R⁻¹) (C *ᵥ b) 0 1).x = R *ᵥ (((b ⬝ᵥ z) / (z ⬝ᵥ (A *ᵥ z))) • z) := by
  simpa using ((preconditioned_conjugate_gradient hn hA hM b 0).1 1).symm

-- An exact initial solution is unchanged, including the zero-denominator update.
example (x₀ : Fin n → ℝ) :
    let R := ((Matrix.cholesky_factorization M).1 hM).choose
    let C := R⁻¹ᵀ
    (iterate (C * A * R⁻¹) (C *ᵥ (A *ᵥ x₀)) (R *ᵥ x₀) 1).x = R *ᵥ x₀ := by
  simpa using ((preconditioned_conjugate_gradient hn hA hM (A *ᵥ x₀) x₀).1 1).symm

-- Every complex root of the preconditioned characteristic polynomial is a positive real.
example (z : ℂ) (hz : aeval z (M⁻¹ * A).charpoly = 0) : ∃ t : ℝ, 0 < t ∧ (t : ℂ) = z := by
  obtain ⟨ev, he, hpos, -⟩ := (preconditioned_conjugate_gradient hn hA hM 0 0).2
  rw [he, map_prod] at hz
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hz
  refine ⟨ev i, hpos i, ?_⟩
  simpa using (sub_eq_zero.mp (by simpa using hi : z - (ev i : ℂ) = 0)).symm
