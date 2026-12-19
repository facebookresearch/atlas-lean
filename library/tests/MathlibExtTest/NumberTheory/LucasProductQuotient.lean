/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LucasProductQuotient

open MathlibExt.NumberTheory.SuperFibocatalanWanted

-- A repeated factor in the denominator cannot be canceled twice by one numerator factor.
example : ¬ ∃ q : MvPolynomial (Fin 2) ℤ, q * ([2, 2].map lucasPoly).prod =
    ([4].map lucasPoly).prod := by
  intro h
  have hcount := (lucasPoly_prod_quotient_iff [4] [2, 2] (by decide) (by decide)).1.mp h 2 (by decide)
  exact (by decide : ¬(2 ≤ 1)) hcount

-- The lower endpoint n = 1 includes the cleared factorial identity.
example : lucasPoly 3 * (lucasPoly 3 * lucasFactorial 2) * (lucasFactorial 1 * lucasFactorial 2) =
    (lucasFactorial 3 * lucasFactorial 1) * lucasFactorial 3 :=
  (exists_nonneg_poly_lucasQuotient 1 le_rfl).1

-- At n = 2 the extra factor {2} supplies the third even index in the numerator.
example : ∃ p : MvPolynomial (Fin 2) ℤ, (∀ σ, 0 ≤ p.coeff σ) ∧
    p * (lucasFactorial 4 * lucasFactorial 2) = lucasPoly 5 * lucasPoly 2 * lucasFactorial 4 :=
  (exists_nonneg_poly_lucasQuotient 2 (by decide)).2

-- Without that factor the quotient is not even a polynomial.
example : ¬ ∃ p : MvPolynomial (Fin 2) ℤ, p * ([4, 3, 2, 1, 2, 1].map lucasPoly).prod =
    ([5, 4, 3, 2, 1].map lucasPoly).prod := by
  intro h
  have hcount := (lucasPoly_prod_quotient_iff [5, 4, 3, 2, 1] [4, 3, 2, 1, 2, 1]
    (by decide) (by decide)).1.mp h 2 (by decide)
  exact (by decide : ¬(3 ≤ 2)) hcount

-- All five factorials are empty at the origin.
example : ∃ p : MvPolynomial (Fin 2) ℤ, (∀ σ, 0 ≤ p.coeff σ) ∧ p = 1 := by
  simpa [lucasFactorial] using exists_nonneg_poly_superLucasCatalan 0 0

-- On the diagonal the sum and both doubled indices coincide.
example (n : ℕ) : ∃ p : MvPolynomial (Fin 2) ℤ, (∀ σ, 0 ≤ p.coeff σ) ∧
    p * (lucasFactorial n ^ 2 * lucasFactorial (2 * n)) = lucasFactorial (2 * n) ^ 2 := by
  simpa only [pow_two, two_mul] using exists_nonneg_poly_superLucasCatalan n n
