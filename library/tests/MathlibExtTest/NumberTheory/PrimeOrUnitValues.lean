/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeOrUnitValues
import Mathlib.Tactic.NormNum.Prime

open Polynomial

-- Use the criterion itself at degree one; values −1, 1 and 2 illustrate both alternatives.
example : ¬ ∃ g h : ℤ[X], g.natDegree < (X : ℤ[X]).natDegree ∧
    h.natDegree < (X : ℤ[X]).natDegree ∧ X = g * h := by
  apply not_factor_of_many_prime_or_unit_values (s := {-1, 1, 2})
  · simp
  · norm_num
  · norm_num
