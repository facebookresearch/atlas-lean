/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Polynomial.RationalRoot

/-!
# Tests for rational roots of integer polynomials
-/

open Polynomial

-- A negative denominator and a coefficient index above the degree.
example {f : Polynomial ℤ} (hm : f.natDegree ≤ 1) (hroot : aeval (3 / 2 : ℚ) f = 0) :
    (-3 : ℤ) ∣ f.coeff 0 ∧ (-2 : ℤ) ∣ f.coeff 2 :=
  dvd_coeffs_of_rational_root (hm.trans (by decide)) (by decide) (by decide) (by simp) hroot

-- Both the root and the polynomial can be zero.
example : (0 : ℤ) ∣ (0 : Polynomial ℤ).coeff 0 ∧ (-1 : ℤ) ∣ (0 : Polynomial ℤ).coeff 0 :=
  dvd_coeffs_of_rational_root (r := 0) (by simp) (by decide) (by decide) (by simp) (by simp)
