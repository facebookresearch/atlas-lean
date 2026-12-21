/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Polynomial.LaurentDivisibilityAddition

/-! # Tests for the Laurent divisibility criterion for addition -/

open LaurentPolynomial

-- Opposite exponents cancel, so both subtracted monomials are constant.
example (n : ℤ) : (T 1 - 1 : ℤ[T;T⁻¹]) ^ 2 ∣ T n + T (-n) - 1 - 1 := by
  simpa using (T_sub_one_sq_dvd_iff_add n (-n) 0).2 (add_neg_cancel n).symm

-- With a zero summand, shifting the proposed sum by one destroys divisibility.
example (n : ℤ) : ¬ (T 1 - 1 : ℤ[T;T⁻¹]) ^ 2 ∣ T n + T 0 - T (n + 1) - 1 := by
  rw [T_sub_one_sq_dvd_iff_add]
  omega
