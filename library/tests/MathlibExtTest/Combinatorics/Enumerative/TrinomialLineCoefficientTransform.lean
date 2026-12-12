/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.TrinomialLineCoefficientTransform
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Finite coefficient checks and API tests for the two line transforms. -/

open PowerSeries MetaMathlibExt

private noncomputable def A : PowerSeries ℂ := 1 - C 2 * X
private noncomputable def Q : PowerSeries ℂ := 1 - C 2 * X + C 2 ^ 2 * X ^ 2

private theorem firstInput : HasSubst (X * Q * (A ^ 3)⁻¹) :=
  .of_constantCoeff_zero' (by simp)

-- The input `X` selects k = 1. Compute the RHS independently at degree 2;
-- after removing one X, the answer is the sum of first-degree contributions -4 + 2 + 6.
private theorem rationalCoeff :
    coeff 2 (Q * A⁻¹ * (X : PowerSeries ℂ).subst (X * Q * (A ^ 3)⁻¹)) = 4 := by
  rw [subst_X firstInput, show Q * A⁻¹ * (X * Q * (A ^ 3)⁻¹) =
    X ^ 1 * ((Q * Q) * (A⁻¹ * (A ^ 3)⁻¹)) by simp only [pow_one]; ac_rfl]
  change coeff (1 + 1) (X ^ 1 * ((Q * Q) * (A⁻¹ * (A ^ 3)⁻¹))) = 4
  rw [coeff_X_pow_mul]
  have hA : constantCoeff A = 1 := by simp [A]
  have hQ : constantCoeff Q = 1 := by simp [Q]
  have cA : coeff 1 A = -2 := by simp [A, coeff_one]
  have cQ : coeff 1 Q = -2 := by simp [Q, coeff_one, coeff_X_pow, ← map_pow]
  have invCoeff (g : PowerSeries ℂ) (hg : constantCoeff g = 1) :
      coeff 1 g⁻¹ = -coeff 1 g := by
    have h := congrArg (coeff 1) (PowerSeries.mul_inv_cancel g (by simp [hg]))
    simp only [coeff_one_mul, constantCoeff_inv, hg, inv_one, mul_one,
      coeff_one, Nat.one_ne_zero, ite_false] at h
    linear_combination h
  rw [coeff_one_mul, coeff_one_mul Q Q, coeff_one_mul A⁻¹ (A ^ 3)⁻¹,
    invCoeff A hA, invCoeff (A ^ 3) (by simp [hA]), coeff_one_pow]
  norm_num [cA, cQ, hA, hQ]

private theorem firstFiniteSum :
    ∑ k ∈ Finset.range 3, (trinomialCoefficient (1 + 1 * k) (0 + 3 * k) : ℂ) *
      (2 : ℂ) ^ (2 * (1 + 1 * k) - (0 + 3 * k)) * coeff k X = 4 := by
  have hrow : trinomialCoefficient 2 3 = 2 := by
    unfold trinomialCoefficient
    rw [show (1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ 2 =
      1 + 2 * Polynomial.X + 3 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 + Polynomial.X ^ 4 by
        ring]
    norm_num [Polynomial.coeff_one, Polynomial.coeff_mul_natCast, Polynomial.coeff_natCast_mul,
      Polynomial.coeff_X, Polynomial.coeff_X_pow]
  norm_num [Finset.sum_range_succ, coeff_X, hrow]

example :
    ∑ k ∈ Finset.range 3, (trinomialCoefficient (1 + 1 * k) (0 + 3 * k) : ℂ) *
      (2 : ℂ) ^ (2 * (1 + 1 * k) - (0 + 3 * k)) * coeff k X =
      coeff 2 (Q * A⁻¹ * (X : PowerSeries ℂ).subst (X * Q * (A ^ 3)⁻¹)) := by
  simpa [A, Q] using
    (sum_trinomialCoefficient_mul_coeff_eq_coeff_subst 1 0 1 3 3 2
      (by decide) (by decide) (1 / 2) 2 (-1) X).1

example : coeff 2 (Q * A⁻¹ * (X : PowerSeries ℂ).subst (X * Q * (A ^ 3)⁻¹)) ≠ 5 := by
  rw [rationalCoeff]
  norm_num

private noncomputable def P (z u : ℂ) : PowerSeries ℂ :=
  (binomialSeries ℂ u).subst (C z * X + C z ^ 2 * X ^ 2)

private theorem coeff_one_binomial_subst (U : PowerSeries ℂ) (hU : constantCoeff U = 0) (u : ℂ) :
    coeff 1 ((binomialSeries ℂ u).subst U) = u * coeff 1 U := by
  have bound : ∀ k : ℕ, 1 < k → coeff 1 (U ^ k) = 0 := fun k hk ↦
    coeff_of_lt_order 1 ((ENat.natCast_lt_natCast.mpr hk).trans_le
      (le_order_pow_of_constantCoeff_eq_zero k hU))
  rw [coeff_subst' (.of_constantCoeff_zero' hU),
    finsum_eq_sum_of_support_subset _ (s := Finset.range 2)]
  · simp [Finset.sum_range_succ, binomialSeries_coeff, coeff_one]
  · intro k hk
    by_contra h
    exact hk (by simp [bound k (by simpa using h)])

private theorem constant_P (z u : ℂ) : constantCoeff (P z u) = 1 := by
  have h : constantCoeff (C z * X + C z ^ 2 * X ^ 2 : PowerSeries ℂ) = 0 := by simp
  change MvPowerSeries.constantCoeff ((binomialSeries ℂ u).subst
    (C z * X + C z ^ 2 * X ^ 2)) = 1
  simpa using (constantCoeff_subst_of_constantCoeff_zero h (binomialSeries ℂ u))

private theorem linear_P (z u : ℂ) : coeff 1 (P z u) = u * z := by
  rw [P, coeff_one_binomial_subst _ (by simp)]
  simp [coeff_X_pow, ← map_pow]

private theorem secondInput (z u : ℂ) : HasSubst (X ^ 2 * P z u) :=
  .of_constantCoeff_zero' (by simp)

-- A fractional exponent, negative a′, and a shift of two. The product on the
-- RHS is checked at degree 1 after extracting its explicit X².
private theorem binomialCoeff (z : ℂ) :
    coeff 3 (P z (1 / 2) * (X : PowerSeries ℂ).subst (X ^ 2 * P z (-1))) = -z / 2 := by
  rw [subst_X (secondInput z (-1)), mul_left_comm, show (3 : ℕ) = 1 + 2 by decide,
    coeff_X_pow_mul, coeff_one_mul, constant_P, constant_P, linear_P, linear_P]
  ring

example : coeff 3 (P 2 (1 / 2) * (X : PowerSeries ℂ).subst (X ^ 2 * P 2 (-1))) = -1 := by
  rw [binomialCoeff]
  norm_num

example : coeff 3 (P 2 (1 / 2) * (X : PowerSeries ℂ).subst (X ^ 2 * P 2 (-1))) ≠ 1 := by
  rw [binomialCoeff]
  norm_num

-- Degree zero after the shift survives even at z = 0 (the factor is 0^0).
example : coeff 2 (P 0 (1 / 2) * (X : PowerSeries ℂ).subst (X ^ 2 * P 0 (-1))) = 1 := by
  rw [subst_X (secondInput 0 (-1)), mul_left_comm, show (2 : ℕ) = 0 + 2 by decide,
    coeff_X_pow_mul, coeff_zero_eq_constantCoeff_apply, map_mul, constant_P, constant_P, mul_one]

example : coeff 3 (P 2 (1 / 2) * (X : PowerSeries ℂ).subst (X ^ 2 * P 2 (-1))) = -1 := by
  have h := (sum_trinomialCoefficient_mul_coeff_eq_coeff_subst 1 0 1 3 3 2
    (by decide) (by decide) (1 / 2) 2 (-1) X).2
  have hlinear := coeff_one_binomial_subst (X + X ^ 2 : PowerSeries ℂ) (by simp)
  norm_num [-binomialSeries_add, Finset.sum_range_succ, coeff_X, coeff_X_pow, hlinear] at h
  simpa [P] using h.symm

-- The k = 2 term lies beyond the cutoff m / c = 1.
example : coeff 3 (P 2 (1 / 2) * (X ^ 2 : PowerSeries ℂ).subst (X ^ 2 * P 2 (-1))) = 0 := by
  have h := secondInput 2 (-1)
  rw [subst_pow h, subst_X h, mul_pow, ← pow_mul, mul_left_comm, coeff_X_pow_mul']
  rw [ite_eq_right (by decide : ¬ 2 * 2 ≤ 3)]
