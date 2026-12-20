/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeWeightedCubicNoRationalPoint

import Mathlib.Tactic.NormNum
open MetaMathlibExt

example (x y : ℚ) : x ^ 3 + 2 * y ^ 3 + 4 ≠ 0 := by
  intro h
  have H := (prime_weighted_diagonal_cubic_no_rational_point 2 Nat.prime_two x y 1).1
    (by norm_num; exact h)
  exact one_ne_zero H.2.2
