/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.PoleResiduePolynomial

open Complex Filter Polynomial

-- A simple pole has constant polynomial, with the factor `1 / a` even for `n = 0`.
example {a : ℂ} (ha : a ≠ 0) (n : ℕ) :
    residue (fun z ↦ (z - a)⁻¹ * (z ^ (n + 1))⁻¹) a = (a ^ (n + 1))⁻¹ := by
  obtain ⟨P, hd, hc, he⟩ := exists_residue_polynomial_of_pole (m := 1)
    (F := fun z ↦ (z - a)⁻¹) (H := fun _ ↦ 1) ha le_rfl analyticAt_const one_ne_zero
    (Eventually.of_forall fun z ↦ by simp)
  rw [leadingCoeff, hd] at hc
  rw [he n, eq_C_of_natDegree_eq_zero hd, eval_C, hc]
  simp [pow_succ, mul_comm]

-- The leading coefficient of the residue itself, not its negative, at a double pole.
example : ∃ P : ℂ[X], P.natDegree = 1 ∧ P.leadingCoeff = -1 ∧
    ∀ n : ℕ, residue (fun z ↦ ((z - 1) ^ 2)⁻¹ * (z ^ (n + 1))⁻¹) 1 = P.eval (n : ℂ) := by
  simpa using exists_residue_polynomial_of_pole (a := 1) (m := 2)
    (F := fun z ↦ ((z - 1) ^ 2)⁻¹) (H := fun _ ↦ 1) one_ne_zero (by decide)
    analyticAt_const one_ne_zero (Eventually.of_forall fun z ↦ by simp)

#print axioms Complex.exists_residue_polynomial_of_pole
