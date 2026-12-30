/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.Ring
import MathlibExt.Algebra.MvPolynomial.HasseDeriv

/-!
# Multivariate Hasse derivatives of small polynomials
-/

open MvPolynomial

/-- The Hasse derivative of order zero is the polynomial itself. -/
example {n : ℕ} {F : Type*} [Field F] (P : MvPolynomial (Fin n) F) : P.hasseDeriv 0 = P := by
  unfold hasseDeriv
  rw [← constantCoeff_eq]
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- In one variable, the first Hasse derivative of `X` is `1`. -/
example : (X 0 : MvPolynomial (Fin 1) ℚ).hasseDeriv (Finsupp.single 0 1) = 1 := by
  simp [hasseDeriv, coeff_X, coeff_C, @eq_comm _ (0 : Fin 1 →₀ ℕ)]

/-- In one variable, `X ^ 2` at `X + Z` is `X ^ 2 + 2 X Z + Z ^ 2`. -/
private theorem aeval_X_sq :
    (aeval (fun i => C (X i) + X i) (X 0 ^ 2 : MvPolynomial (Fin 1) ℚ) :
        MvPolynomial (Fin 1) (MvPolynomial (Fin 1) ℚ)) =
      C (X 0 ^ 2) + C (2 * X 0) * X 0 + X 0 ^ 2 := by
  simp only [map_pow, aeval_X, map_mul, map_ofNat]
  ring

/-- In one variable, the first Hasse derivative of `X ^ 2` is `2 X`. -/
example : (X 0 ^ 2 : MvPolynomial (Fin 1) ℚ).hasseDeriv (Finsupp.single 0 1) = 2 * X 0 := by
  rw [hasseDeriv, aeval_X_sq]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  rw [coeff_C, coeff_C_mul, coeff_X, coeff_X_pow]
  simp [@eq_comm _ (0 : Fin 1 →₀ ℕ)]

/-- In one variable, the second Hasse derivative of `X ^ 2` is `1`. -/
example : (X 0 ^ 2 : MvPolynomial (Fin 1) ℚ).hasseDeriv (Finsupp.single 0 2) = 1 := by
  rw [hasseDeriv, aeval_X_sq]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  rw [coeff_C, coeff_C_mul, coeff_X, coeff_X_pow]
  simp [@eq_comm _ (0 : Fin 1 →₀ ℕ)]

/-- In two variables, the Hasse derivative of order `(1, 1)` of `X₁ X₂` is `1`. -/
example : (X 0 * X 1 : MvPolynomial (Fin 2) ℚ).hasseDeriv
    (Finsupp.single 0 1 + Finsupp.single 1 1) = 1 := by
  have h : (aeval (fun i => C (X i) + X i) (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) :
        MvPolynomial (Fin 2) (MvPolynomial (Fin 2) ℚ)) =
      C (X 0 * X 1) + C (X 0) * X 1 + C (X 1) * X 0 + X 0 * X 1 := by
    simp only [map_mul, aeval_X]
    ring
  rw [hasseDeriv, h]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  rw [coeff_C, coeff_C_mul, coeff_C_mul, coeff_mul_X, coeff_X, coeff_X, coeff_X]
  simp [Finsupp.ext_iff, Fin.forall_fin_two]
