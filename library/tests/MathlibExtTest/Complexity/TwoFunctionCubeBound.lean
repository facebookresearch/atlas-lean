/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TwoFunctionCubeBound
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (f g : BoolCube 3 → ℝ) :=
  two_function_cube_bound f g 2 (1/2) 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
