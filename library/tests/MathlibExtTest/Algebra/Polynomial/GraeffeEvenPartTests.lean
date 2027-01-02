/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Polynomial.GraeffeEvenPart
import Mathlib.Basic.Complex.Basic

/-!
# Tests for the even coefficient polynomial

For $P(X) = X^4 + 3X^3 + 2X^2 + X + 5$ over $\mathbb{Z}$ the even coefficient polynomial is
$E_P(Y) = Y^2 + 2Y + 5$, and the polynomial $X^3 + X$, whose coefficients at even positions all
vanish, has even coefficient polynomial $0$.
-/

public section

open _root_.Polynomial

namespace MathlibExtTest.Algebra.Polynomial.GraeffeEvenPartTests

example :
    graeffeEvenPart (X ^ 4 + C 3 * X ^ 3 + C 2 * X ^ 2 + X + C 5 : ℤ[X]) =
      X ^ 2 + C 2 * X + C 5 := by
  ext j
  simp only [coeff_graeffeEvenPart, coeff_add, coeff_X_pow, coeff_X, coeff_C, coeff_C_mul]
  rcases j with _ | _ | _ | j <;> simp
  omega

example : graeffeEvenPart (X ^ 3 + X : ℤ[X]) = 0 := by
  rw [graeffeEvenPart_eq_zero_iff]
  intro j
  simp only [coeff_add, coeff_X_pow, coeff_X]
  split_ifs <;> omega

example (Q : ℂ[X]) (j : ℕ) : (graeffeEvenPart Q).coeff j = Q.coeff (2 * j) :=
  coeff_graeffeEvenPart Q j

end MathlibExtTest.Algebra.Polynomial.GraeffeEvenPartTests
