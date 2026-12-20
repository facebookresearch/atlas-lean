/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ConsecutiveProductCube
import Mathlib.Tactic

-- In particular, negative y cannot produce a cube either.
example (x y : ℤ) (hy : y < 0) : y ^ 2 - y ≠ x ^ 3 := by
  intro h
  have := (Int.sq_sub_self_eq_cube_iff x y).mp h
  omega

example : (1 : ℤ) ^ 2 - 1 = 0 ^ 3 := (Int.sq_sub_self_eq_cube_iff 0 1).mpr (by decide)
