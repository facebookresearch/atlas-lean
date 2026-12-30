/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Polynomial.GraeffeOddPart

/-!
# Odd coefficient polynomial tests

* For `P = 1 + 2X + 3X² + 4X³ + 5X⁴` over `ℤ`, the odd coefficient polynomial is `2 + 4X`.
* For `X` itself, the odd coefficient polynomial is the constant `1`, so it is nonzero.
* For `1 + X²`, with no odd-position coefficient, the odd coefficient polynomial is zero.
-/

namespace MathlibExtTest.Algebra.Polynomial.GraeffeOddPart

open _root_.Polynomial

/-- The quartic `1 + 2X + 3X² + 4X³ + 5X⁴` over `ℤ`. -/
private noncomputable def quartic : ℤ[X] := 1 + C 2 * X + C 3 * X ^ 2 + C 4 * X ^ 3 + C 5 * X ^ 4

/-- The odd coefficient polynomial of `1 + 2X + 3X² + 4X³ + 5X⁴` is `2 + 4X`. -/
example : graeffeOddPart quartic = C 2 + C 4 * X := by
  ext j
  rw [coeff_graeffeOddPart]
  rcases j with _ | _ | j
  · simp [quartic, coeff_X, coeff_X_pow, coeff_one]
  · simp [quartic, coeff_X, coeff_X_pow, coeff_one]
  · simp [quartic, coeff_X, coeff_X_pow, coeff_one]
    omega

/-- The odd coefficient polynomial of `X` is the constant `1`: the coefficient of `X` becomes the
constant term. -/
example : graeffeOddPart (X : ℤ[X]) = 1 := by
  ext j
  rw [coeff_graeffeOddPart]
  rcases j with _ | j <;> simp [coeff_X, coeff_one]

/-- The odd coefficient polynomial of `X` is not zero. -/
example : graeffeOddPart (X : ℤ[X]) ≠ 0 := by
  rw [Ne, graeffeOddPart_eq_zero_iff]
  intro h
  simpa using h 0

/-- The odd coefficient polynomial of `1 + X²` is zero. -/
example : graeffeOddPart (1 + X ^ 2 : ℤ[X]) = 0 := by
  rw [graeffeOddPart_eq_zero_iff]
  intro j
  simp [coeff_one, coeff_X_pow]

end MathlibExtTest.Algebra.Polynomial.GraeffeOddPart
