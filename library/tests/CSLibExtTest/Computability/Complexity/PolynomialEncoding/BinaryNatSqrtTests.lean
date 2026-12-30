/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatSqrt

/-! Regression tests for the polynomial-time integer square root of binary natural numbers. -/

open MetaMathlibExt.ComplexityTheory Cslib.Complexity.PolynomialEncoding.BinaryNatSqrt

-- Binary search for `⌊√10⌋ = 3` from `(10, 0, 11)` in four steps, one per bit of `10`.
example : (sqrtStep^[4] (10, 0, 11)).2.1 = 3 := by decide
-- A perfect square, and the edge cases `0` and `1`.
example : (sqrtStep^[6] (49, 0, 50)).2.1 = 7 := by decide
example : (sqrtStep^[0] (0, 0, 1)).2.1 = 0 := by decide
example : (sqrtStep^[1] (1, 0, 2)).2.1 = 1 := by decide

example : (sqrtStep^[4] (10, 0, 11)).2.1 = Nat.sqrt 10 :=
  iterate_sqrtStep 10 4 0 11 (by decide) (by decide) (by decide) (by decide)

example : IsPolyTime Nat.sqrt := isPolyTime_natSqrt
