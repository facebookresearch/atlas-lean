/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FunctionField.FrobeniusPairing
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

namespace MathlibExtTest.NumberTheory.FunctionField.FrobeniusPairing

open Polynomial

-- Over the field with two elements, the pairing squares both arguments.
example (A B : (ZMod 2)[X]) : frobeniusPairing A B = X * A ^ 2 + B ^ 2 := by
  rw [frobeniusPairing, ZMod.ringChar_zmod_n]

-- A concrete value over the field with two elements: δ(Z, 1) = Z³ + 1.
example : frobeniusPairing (X : (ZMod 2)[X]) 1 = X ^ 3 + 1 := by
  rw [frobeniusPairing, ZMod.ringChar_zmod_n]
  ring

-- Over the field with three elements, δ(1, Z) = Z + Z³.
example : frobeniusPairing (1 : (ZMod 3)[X]) X = X + X ^ 3 := by
  rw [frobeniusPairing, ZMod.ringChar_zmod_n]
  ring

-- Over the field with two elements, δ(Z, 1) exceeds Z³ by 1.
example : frobeniusPairing (X : (ZMod 2)[X]) 1 - X ^ 3 = 1 := by
  rw [frobeniusPairing, ZMod.ringChar_zmod_n]
  ring

end MathlibExtTest.NumberTheory.FunctionField.FrobeniusPairing
