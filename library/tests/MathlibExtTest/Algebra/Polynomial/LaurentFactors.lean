/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Polynomial.LaurentFactors

/-!
# Checks for Laurent unit factors

In the presentation $(X+1)/X=1+X^{-1}$ both the constant and the negative power must count.
-/

open LaurentFactors LaurentPolynomial Polynomial

variable {K : Type*} [Field K]

example (B : K[X]) (hb : B ≠ 0) : embed (aeval (T 1 : LaurentPolynomial K) B) ≠ 0 := by
  apply denominator_ne_zero _ hb
  rintro ⟨c, he⟩
  rw [← Polynomial.toLaurent_X, ← Polynomial.toLaurent_C, Polynomial.toLaurent_inj] at he
  exact Polynomial.X_ne_C c he

example : ((T (-1) + 1 : LaurentPolynomial K).coeff.support.card = 2) ∧
    (1 : LaurentPolynomial K).coeff.support.card = 1 := by
  have einv : embed (T (-1) : LaurentPolynomial K) * RatFunc.X = 1 := by
    have e : embed (T 1 : LaurentPolynomial K) = RatFunc.X := by
      have ev := LaurentPolynomial.eval₂_T_n RatFunc.C
        (Units.mk0 (RatFunc.X (K := K)) RatFunc.X_ne_zero) 1
      rw [pow_one] at ev
      exact ev
    rw [← e, ← map_mul, ← T_add, neg_add_cancel, T_zero, map_one]
  have ep : (X + 1 : K[X]).support = {0, 1} := by
    ext i
    rcases i with _ | _ | i <;> simp [Polynomial.mem_support_iff, coeff_X, coeff_one]
  have h := reduced (X + 1) X (X + 1) 1 (T (-1) : LaurentPolynomial K)
    (IsCoprime.add_one_left_of_dvd (dvd_refl _)) isCoprime_one_right X_ne_zero
    (by simp) (by
      simp only [map_add, map_one, RatFunc.algebraMap_X, aeval_X, div_one]
      rw [div_eq_iff RatFunc.X_ne_zero, add_mul, einv, one_mul, add_comm])
  obtain ⟨_, _, _, _, ha, hb⟩ := h
  simpa [ep, Polynomial.support_X] using And.intro ha hb
