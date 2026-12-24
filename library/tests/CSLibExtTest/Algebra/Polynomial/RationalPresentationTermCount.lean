/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Polynomial.RationalPresentationTermCount

/-!
# Tests for the term count of a rational presentation
-/

open Polynomial

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]

example : rationalPresentationTermCount 0 (X : k[X]) X_ne_zero = 1 := by
  simp [rationalPresentationTermCount]

example : rationalPresentationTermCount (1 : k[X]) 1 one_ne_zero = 2 := by
  have h : (1 : k[X]).support = {0} := by simpa using support_C (one_ne_zero (α := k))
  simp [rationalPresentationTermCount, h]

-- The same quotient with a common binomial factor has four terms, not two.
example : rationalPresentationTermCount (X + 1 : k[X]) (X + 1)
    (by simpa using X_add_C_ne_zero (1 : k)) = 4 := by
  have h : (X + 1 : k[X]).support = {0, 1} := by
    ext i
    simp only [mem_support_iff, coeff_add, coeff_X, coeff_one]
    by_cases h₀ : i = 0
    · simp [h₀]
    by_cases h₁ : i = 1
    · simp [h₁]
    simp [h₀, h₁, Ne.symm h₁]
  simp [rationalPresentationTermCount, h]
