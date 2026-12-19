/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Conics.InertPrime

example (x y : ℚ) : x ^ 2 + y ^ 2 ≠ 3 := fun h ↦ by
  have hh := (Rat.sq_add_sq_eq_three_mul_sq (x := x) (y := y) (z := 1)).mp (by simpa using h)
  exact one_ne_zero hh.2.2
