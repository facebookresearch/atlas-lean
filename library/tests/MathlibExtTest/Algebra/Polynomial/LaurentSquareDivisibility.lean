/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Polynomial.LaurentSquareDivisibility

open LaurentPolynomial

-- A negative exponent can give a positive square, but the sign of its partner matters.
example (w : ℤ) :
    (T 1 - 1 : ℤ[T;T⁻¹]) ^ 3 ∣ T (-2) + (1 - T 1) * T 4 + T w + T 1 - 3 ↔ w = 2 := by
  rw [T_sub_one_pow_three_dvd_iff_sq_and_neg, neg_neg, and_iff_right (by decide)]

-- At exponent zero the middle monomial must also be constant.
example (v : ℤ) :
    (T 1 - 1 : ℤ[T;T⁻¹]) ^ 3 ∣ T 0 + (1 - T 1) * T v + T 0 + T 1 - 3 ↔ v = 0 := by
  rw [T_sub_one_pow_three_dvd_iff_sq_and_neg]
  simp
