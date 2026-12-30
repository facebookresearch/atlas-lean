/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Polynomial.DilatedBesselPolynomial

/-!
# Tests for the connection coefficients of a dilated Bessel polynomial

* The constant coefficient of `q_s` is a multiple of the top coefficient of the classical Bessel
  polynomial `y_s`.
* For `n = 2` and `a = 1 / 2` the coefficients are `1 / 2`, `1 / 4` and `1 / 4`.
-/

open MathlibExt.BesselPolynomial MetaMathlibExt

example (s : ℕ) : (normalizedBesselPolynomial s).coeff 0 =
    2 ^ s * s.factorial / (2 * s).factorial * ((besselPolynomial s).coeff s : ℝ) := by
  simpa using coeff_normalizedBesselPolynomial_sub (le_refl s)

example : dilationCoeff 2 0 (1 / 2) = 1 / 2 ∧ dilationCoeff 2 1 (1 / 2) = 1 / 4 ∧
    dilationCoeff 2 2 (1 / 2) = 1 / 4 := by
  norm_num [dilationCoeff, Nat.choose]
