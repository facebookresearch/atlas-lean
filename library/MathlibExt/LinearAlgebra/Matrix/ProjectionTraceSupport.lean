/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Order

/-!
# Projections supporting a density matrix

For a positive semidefinite `ρ` with trace `1` and an orthogonal projection `P` (`P² = P`, `P`
Hermitian), `tr(P ρ) = 1` if and only if `P ρ P = ρ`, i.e. `P` supports `ρ`.

## Main declarations

* `Matrix.PosSemidef.trace_mul_eq_one_iff`
-/

@[expose] public section

open Matrix
open scoped MatrixOrder ComplexOrder

namespace Matrix.PosSemidef

/-- For a density matrix `ρ` (positive semidefinite with trace `1`) and an orthogonal projection `P`,
`tr(P ρ) = 1` if and only if `P ρ P = ρ`. -/
theorem trace_mul_eq_one_iff {n : Type*} [Fintype n]
    {𝕜 : Type*} [RCLike 𝕜]
    (ρ P : Matrix n n 𝕜)
    (hρ_psd : ρ.PosSemidef) (hρ_tr : ρ.trace = 1)
    (hP_idem : P * P = P) (hP_sa : P.IsHermitian) :
    (P * ρ).trace = 1 ↔ P * ρ * P = ρ := by
  classical
  have hP_star : star P = P := by
    rw [star_eq_conjTranspose]; exact hP_sa.eq
  have hρ_star : star ρ = ρ := by
    rw [star_eq_conjTranspose]; exact hρ_psd.isHermitian.eq
  constructor
  · intro h
    obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ_psd.nonneg
    set Q := (1 : Matrix n n 𝕜) - P with hQ_def
    have hQ_star : star Q = Q := by
      simp [hQ_def, hP_star]
    have hPQ : P * Q = 0 := by
      rw [hQ_def, mul_sub, mul_one, hP_idem, sub_self]
    have hQ_idem : Q * Q = Q := by
      rw [hQ_def, sub_mul, one_mul, hPQ, sub_zero]
    have htrQρ : (Q * ρ).trace = 0 := by
      have h1 : (Q * ρ).trace = ρ.trace - (P * ρ).trace := by
        simp [hQ_def, sub_mul, trace_sub]
      rw [h1, hρ_tr, h, sub_self]
    have hfact : star (B * Q) * (B * Q) = Q * ρ * Q := by
      rw [StarMul.star_mul, mul_assoc, ← mul_assoc (star B) B Q, ← hB, hQ_star,
          mul_assoc]
    have htrBQ : (star (B * Q) * (B * Q)).trace = 0 := by
      rw [hfact, show (Q * ρ * Q).trace = (Q * Q * ρ).trace from trace_mul_cycle Q ρ Q,
          hQ_idem, htrQρ]
    have hBQ : B * Q = 0 := by
      have h2 : ((B * Q)ᴴ * (B * Q)).trace = 0 := by
        rwa [← star_eq_conjTranspose]
      exact trace_conjTranspose_mul_self_eq_zero_iff.mp h2
    have hρQ : ρ * Q = 0 := by
      calc ρ * Q = star B * B * Q := by rw [← hB]
        _ = star B * (B * Q) := by rw [mul_assoc]
        _ = 0 := by rw [hBQ, mul_zero]
    have hρP : ρ = ρ * P := by
      have h1 : ρ * (1 - P) = 0 := hρQ
      rwa [mul_sub, mul_one, sub_eq_zero] at h1
    have hPρ : P * ρ = ρ := by
      have h1 := congr_arg star hρP
      rwa [StarMul.star_mul, hP_star, hρ_star, eq_comm] at h1
    calc P * ρ * P = ρ * P := by rw [hPρ]
      _ = ρ := hρP.symm
  · intro h
    have h1 : (P * ρ * P).trace = (P * ρ).trace := by
      rw [show (P * ρ * P).trace = (P * P * ρ).trace from trace_mul_cycle P ρ P, hP_idem]
    rw [← h1, h, hρ_tr]

end Matrix.PosSemidef
