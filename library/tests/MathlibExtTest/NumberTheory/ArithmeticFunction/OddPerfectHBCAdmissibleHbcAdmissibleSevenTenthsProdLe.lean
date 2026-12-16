/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectHBCAdmissibleHbcAdmissibleSevenTenthsProdLe

/-! # Tests for the product bound for HBC-admissible tuples at $7/10$ -/

open Finset MetaMathlibExt

namespace OddPerfectHBCAdmissibleHbcAdmissibleSevenTenthsProdLeTest

/-- The tuple $(4, 16, 225)$, indexed from $1$. -/
private def sharp (i : ℕ) : ℕ := ([0, 4, 16, 225] : List ℕ).getD i 0

/-- The tuple $(5, 9, 64)$, indexed from $1$. -/
private def wide (i : ℕ) : ℕ := ([0, 5, 9, 64] : List ℕ).getD i 0

private theorem sqrt_fifteen_pow_eight : Real.sqrt 15 ^ 2 ^ 3 = (15 : ℝ) ^ 4 := by
  rw [show (2 : ℕ) ^ 3 = 2 * 4 by norm_num, pow_mul, Real.sq_sqrt (by norm_num)]

private theorem sqrt_fifteen_pow_four : Real.sqrt 15 ^ 2 ^ (3 - 1) = (15 : ℝ) ^ 2 := by
  rw [show (2 : ℕ) ^ (3 - 1) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (by norm_num)]

-- For `(4, 16, 225)` the reciprocal product is exactly `7/10` and the bound is attained:
-- the product `14400` equals `2/7 * (15^4 - 15^2)`.
example : ∏ i ∈ Icc 1 3, (sharp i : ℝ) ≤
    2 / 7 * (Real.sqrt 15 ^ 2 ^ 3 - Real.sqrt 15 ^ 2 ^ (3 - 1)) := by
  refine hbcAdmissible_seven_tenths_prod_le 3 le_rfl sharp (by decide) ?_ ?_ ?_
  · intro i hi1 hi3
    interval_cases i <;> decide
  · rw [show Icc 1 3 = {1, 2, 3} by decide]
    norm_num [sharp]
  · rw [show Icc 1 (3 - 1) = {1, 2} by decide]
    norm_num [sharp]

example : ∏ i ∈ Icc 1 3, (sharp i : ℝ) =
    2 / 7 * (Real.sqrt 15 ^ 2 ^ 3 - Real.sqrt 15 ^ 2 ^ (3 - 1)) := by
  rw [sqrt_fifteen_pow_eight, sqrt_fifteen_pow_four, show Icc 1 3 = {1, 2, 3} by decide]
  norm_num [sharp]

-- For `(5, 9, 64)` the first term exceeds `4` and the bound holds with room to spare.
example : ∏ i ∈ Icc 1 3, (wide i : ℝ) ≤
    2 / 7 * (Real.sqrt 15 ^ 2 ^ 3 - Real.sqrt 15 ^ 2 ^ (3 - 1)) := by
  refine hbcAdmissible_seven_tenths_prod_le 3 le_rfl wide (by decide) ?_ ?_ ?_
  · intro i hi1 hi3
    interval_cases i <;> decide
  · rw [show Icc 1 3 = {1, 2, 3} by decide]
    norm_num [wide]
  · rw [show Icc 1 (3 - 1) = {1, 2} by decide]
    norm_num [wide]

example : ∏ i ∈ Icc 1 3, (wide i : ℝ) <
    2 / 7 * (Real.sqrt 15 ^ 2 ^ 3 - Real.sqrt 15 ^ 2 ^ (3 - 1)) := by
  rw [sqrt_fifteen_pow_eight, sqrt_fifteen_pow_four, show Icc 1 3 = {1, 2, 3} by decide]
  norm_num [wide]

end OddPerfectHBCAdmissibleHbcAdmissibleSevenTenthsProdLeTest
