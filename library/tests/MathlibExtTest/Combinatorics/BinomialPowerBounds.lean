/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.BinomialPowerBounds
import Mathlib.Tactic.NormNum

/-!
# Tests for power bounds on binomial coefficients

Instances of the five bounds at small parameters, the boundary cases `n = 0` and `n = N`, and
the numerical values they bound (`C(6, 2) = 15`, `C(8, 2) = 28`, `C(4, 1) = 4`).
-/

open Real

/-- `(6 / 2) ^ 2 = 9 ≤ C(6, 2) = 15`. -/
example : ((6 : ℝ) / 2) ^ 2 ≤ (Nat.choose 6 2 : ℝ) := by
  simpa using Nat.div_pow_le_choose (N := 6) (n := 2) (by norm_num)

example : (Nat.choose 6 2 : ℝ) = 15 := by norm_num [Nat.choose]

/-- `n = N`: `(N / N) ^ N = 1 = C(N, N)`, so the lower bound is attained. -/
example : (((5 : ℕ) : ℝ) / (5 : ℕ)) ^ 5 ≤ (Nat.choose 5 5 : ℝ) :=
  Nat.div_pow_le_choose le_rfl

/-- `C(6, 2) = 15 ≤ (3 e) ^ 2`. -/
example : (Nat.choose 6 2 : ℝ) ≤ (exp 1 * 6 / 2) ^ 2 := by
  simpa using Nat.choose_le_exp_mul_div_pow (N := 6) (n := 2) (by norm_num) (by norm_num)

/-- `n = 0`: all three terms of the two-sided bound vanish. -/
example : (0 : ℕ) * logb 2 ((7 : ℝ) / (0 : ℕ)) ≤ logb 2 (Nat.choose 7 0) :=
  (Nat.logb_choose_bounds (N := 7) (n := 0) (by norm_num)).1

example : logb 2 (Nat.choose 8 2) ≤ (2 : ℕ) * logb 2 ((8 : ℝ) / (2 : ℕ)) +
    (2 : ℕ) * logb 2 (exp 1) :=
  (Nat.logb_choose_bounds (N := 8) (n := 2) (by norm_num)).2

/-- `m = 1`: `256 / 27 ≤ 5 C(4, 1) = 20`. -/
example : ((256 : ℝ) / 27) ^ 1 ≤ (4 * (1 : ℕ) + 1) * ((4 * 1).choose 1 : ℝ) :=
  Nat.pow_le_mul_choose_four_mul 1

/-- `m = 2`: `(256 / 27) ^ 2 ≈ 89.9 ≤ 9 C(8, 2) = 252`. -/
example : ((256 : ℝ) / 27) ^ 2 ≤ (4 * (2 : ℕ) + 1) * ((4 * 2).choose 2 : ℝ) :=
  Nat.pow_le_mul_choose_four_mul 2

example : ((256 : ℝ) / 27) ^ 2 ≤ 9 * 28 := by norm_num

example : (Nat.choose 8 2 : ℝ) = 28 := by norm_num [Nat.choose]

example : (Nat.choose 4 1 : ℝ) = 4 := by norm_num [Nat.choose]

/-- `m = 0`: `0 ≤ log₂ C(0, 0) + log₂ 1 = 0`. -/
example : (8 - 3 * logb 2 3) * (0 : ℕ) ≤
    logb 2 ((4 * 0).choose 0) + logb 2 (4 * (0 : ℕ) + 1) :=
  Nat.logb_choose_four_mul_ge 0
