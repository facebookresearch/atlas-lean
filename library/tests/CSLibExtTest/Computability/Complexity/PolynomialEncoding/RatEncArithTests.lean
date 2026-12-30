/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PolynomialEncoding.RatEncArith
import Mathlib.Tactic.NormNum

/-! Regression tests for polynomial-time arithmetic on encoded rationals and Gaussian
rationals. -/

open MetaMathlibExt.ComplexityTheory Cslib.Complexity.PolynomialEncoding.RatEncArith
open Cslib.Complexity.Classes (RatEnc toRat toComplex)

-- `1/2 + 1/3 = 5/6`, not reduced.
example : ratEncAdd (false, 1, 2) (false, 1, 3) = (false, 5, 6) := by decide
-- Opposite signs: `1/2 - 1/3 = 1/6`, and `-(1/2) + 1/3 = -(1/6)`.
example : ratEncAdd (false, 1, 2) (true, 1, 3) = (false, 1, 6) := by decide
example : ratEncAdd (true, 1, 2) (false, 1, 3) = (true, 1, 6) := by decide
-- A zero denominator is read as `0` and normalized to `0/1`.
example : ratEncNorm (true, 3, 0) = (false, 0, 1) := by decide
example : ratEncMul (true, 3, 0) (false, 2, 5) = (false, 0, 5) := by decide
example : ratEncAdd (true, 3, 0) (false, 2, 5) = (false, 2, 5) := by decide
example : ratEncSub (false, 1, 4) (false, 1, 4) = (false, 0, 16) := by decide
-- Comparisons, including a negative zero.
example : ratEncLe (true, 1, 2) (false, 0, 1) = true := by decide
example : ratEncLe (false, 1, 2) (false, 1, 3) = false := by decide
example : ratEncLe (true, 0, 7) (false, 0, 1) = true := by decide
example : ratEncLe (false, 0, 1) (true, 0, 7) = true := by decide

example : toRat (ratEncAdd (false, 1, 2) (false, 1, 3)) = 5 / 6 := by
  rw [toRat_ratEncAdd]
  norm_num [toRat]

-- `i * i = -1`.
example : gaussMul ((false, 0, 1), (false, 1, 1)) ((false, 0, 1), (false, 1, 1)) =
    ((true, 1, 1), (false, 0, 1)) := by decide
example : gaussConj ((false, 1, 2), (false, 3, 4)) = ((false, 1, 2), (true, 3, 4)) := rfl

example : IsPolyTime (fun p : RatEnc × RatEnc => ratEncAdd p.1 p.2) := isPolyTime_ratEncAdd
example : IsPolyTime (fun p : RatEnc × RatEnc => ratEncSub p.1 p.2) := isPolyTime_ratEncSub
example : IsPolyTime (fun p : RatEnc × RatEnc => ratEncMul p.1 p.2) := isPolyTime_ratEncMul
example : IsPolyTime (fun p : RatEnc × RatEnc => ratEncLe p.1 p.2) := isPolyTime_ratEncLe
example : IsPolyTime ratEncNeg := isPolyTime_ratEncNeg
example : IsPolyTime (fun p : (RatEnc × RatEnc) × (RatEnc × RatEnc) => gaussMul p.1 p.2) :=
  isPolyTime_gaussMul

example : IsPolyTime (fun z : RatEnc × RatEnc => gaussConj z) := isPolyTime_gaussConj
