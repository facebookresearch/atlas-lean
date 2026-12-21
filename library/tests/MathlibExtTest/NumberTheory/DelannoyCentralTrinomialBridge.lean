/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DelannoyCentralTrinomialBridge
import Mathlib.Tactic.NormNum

open MathlibExt.NumberTheory.DelannoyTriangleWanted MetaMathlibExt

-- The constant term of the square is `1 + 1 + 1`, from exponent pairs `(0, 0)`,
-- `(-1, 1)`, and `(1, -1)`.
example : centralTrinomial 1 1 2 = 3 := by
  have h := congrArg (fun xs : List ℤ => xs[2]?) centralTrinomial_one_one_values
  simpa [show List.range 5 = [0, 1, 2, 3, 4] by decide] using h

-- The coefficient of `x^2` in `(x^2 + x + 1)^2` is `1 + 2`.
example : generalizedCentralTrinomial 1 1 2 = 3 := by
  norm_num [generalizedCentralTrinomial_eq_sum, Finset.sum_range_succ, Nat.choose]

example : centralTrinomial 1 1 2 = generalizedCentralTrinomial 1 1 2 :=
  centralTrinomial_eq_generalizedCentralTrinomial 1 1 2

-- The coefficient of `x^2` in `(x^2 - 3*x + 4)^2` is `9 + 8`.
example : generalizedCentralTrinomial (-3) 4 2 = 17 := by
  norm_num [generalizedCentralTrinomial_eq_sum, Finset.sum_range_succ, Nat.choose]

example : centralTrinomial (-2) (-3) 2 = 17 := by
  rw [centralTrinomial_eq_generalizedCentralTrinomial]
  norm_num [generalizedCentralTrinomial_eq_sum, Finset.sum_range_succ, Nat.choose]

-- With `a = 0`, only `(-3*x)^3` contributes in degree three.
example : generalizedCentralTrinomial (-3) 0 3 = -27 := by
  norm_num [generalizedCentralTrinomial_eq_sum, Finset.sum_range_succ, Nat.choose]

example : centralTrinomial 0 (-3) 3 = -27 := by
  rw [centralTrinomial_eq_generalizedCentralTrinomial]
  norm_num [generalizedCentralTrinomial_eq_sum, Finset.sum_range_succ, Nat.choose]

example : centralTrinomial 0 0 0 = 1 := by
  rw [centralTrinomial_eq_generalizedCentralTrinomial, generalizedCentralTrinomial_zero]
