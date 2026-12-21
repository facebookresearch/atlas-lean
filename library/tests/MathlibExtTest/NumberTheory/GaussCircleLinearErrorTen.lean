/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GaussCircleLinearErrorTen

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
open MetaMathlibExt

example : (({u : ℤ × ℤ | (u.1 : ℝ) ^ 2 + (u.2 : ℝ) ^ 2 ≤ 7 ^ 2} : Set (ℤ × ℤ)).ncard : ℝ)
    ≤ Real.pi * 7 ^ 2 + 10 * 7 := by
  have h := (abs_le.mp (gauss_circle_linear_error_ten 7 (by norm_num))).2
  linarith
