/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import MathlibExt.RingTheory.MvPolynomial.RestrictTotalDegree

/-! Tests for membership in the polynomials of bounded total degree, over a semiring. -/

namespace MvPolynomial

-- The degree bound adds the factors' total degrees: `x₀ x₁` has total degree two.
example : (X 0 * X 1 : MvPolynomial (Fin 2) ℕ) ∈ restrictTotalDegree (Fin 2) ℕ 2 :=
  mul_mem_restrictTotalDegree (by simp)

example : (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) ∉ restrictTotalDegree (Fin 2) ℚ 1 := by
  rw [mem_restrictTotalDegree, totalDegree_mul_of_isDomain (X_ne_zero 0) (X_ne_zero 1)]
  simp

-- `(x₀ + 1) ^ 3` has total degree at most three, from the bound on its base.
example : ((X 0 + 1) ^ 3 : MvPolynomial (Fin 1) ℕ) ∈ restrictTotalDegree (Fin 1) ℕ 3 := by
  refine pow_mem_restrictTotalDegree ?_
  have h := totalDegree_add (X 0 : MvPolynomial (Fin 1) ℕ) 1
  simp only [totalDegree_X, totalDegree_one] at h
  omega

example : (1 : MvPolynomial (Fin 3) ℕ) ∈ restrictTotalDegree (Fin 3) ℕ 0 :=
  one_mem_restrictTotalDegree 0

example : restrictTotalDegree (Fin 2) ℕ 1 ≤ restrictTotalDegree (Fin 2) ℕ 2 :=
  restrictTotalDegree_mono (by norm_num)

end MvPolynomial
