/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.FieldTheory.SeparableGcdTest
import Mathlib.FieldTheory.SplittingField.Construction

/-!
# Tests for the coprimality test for polynomial separability

Over `ℚ`, the polynomial `X` passes the test in its splitting field, and `X ^ 2`, whose root `0`
has multiplicity two, fails it.
-/

namespace MathlibExtTest.FieldTheory.SeparableGcdTest

open Polynomial MetaMathlibExt

-- `X` and its derivative `1` have monic gcd `1`, so its root in a splitting field is simple.
example : ∀ a ∈ (X : ℚ[X]).aroots (SplittingField (X : ℚ[X])),
    ((X : ℚ[X]).map (algebraMap ℚ (SplittingField (X : ℚ[X])))).rootMultiplicity a = 1 :=
  (rootMultiplicity_eq_one_iff_normalize_gcd_derivative_eq_one X X_ne_zero).mpr (by
    rw [derivative_X, normalize_eq_one, EuclideanDomain.gcd_isUnit_iff]
    exact isCoprime_one_right)

-- The root `0` of `X ^ 2` has multiplicity two, so the monic gcd of `X ^ 2` and `2 X` is not `1`.
example : normalize (EuclideanDomain.gcd ((X : ℚ[X]) ^ 2) (derivative (X ^ 2))) ≠ 1 := by
  intro h
  have h1 := (rootMultiplicity_eq_one_iff_normalize_gcd_derivative_eq_one
    (L := SplittingField ((X : ℚ[X]) ^ 2)) (X ^ 2) (pow_ne_zero 2 X_ne_zero)).mpr h 0
    (by simp [aroots])
  have h2 : rootMultiplicity (0 : SplittingField ((X : ℚ[X]) ^ 2)) (X ^ 2) = 2 := by
    simpa using rootMultiplicity_X_sub_C_pow (0 : SplittingField ((X : ℚ[X]) ^ 2)) 2
  simp only [Polynomial.map_pow, map_X] at h1
  omega

end MathlibExtTest.FieldTheory.SeparableGcdTest
