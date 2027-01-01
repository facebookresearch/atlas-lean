/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PolynomialEncoding.BitArith

/-!
# Tests of the arithmetic on bit strings

Addition, comparison, predecessor, normalization and multiplication of little-endian numerals.
-/

open Cslib.Complexity.PolynomialEncoding.Fueled

-- `3 + 1 = 4`, `3 * 2 = 6`, `1 < 2`, `2 - 1 = 1`.
example : bitsVal (addBits [true, true] [true]) = 4 := by
  rw [bitsVal_addBits]; decide

example : bitsVal (mulBits [true, true] [false, true]) = 6 := by
  rw [bitsVal_mulBits]; decide

example : (cmpBits [true] [false, true]).1 = true := by
  rw [(cmpBits_spec _ _).1]; decide

example : (cmpBits [true, false] [true]).2 = true := by
  rw [(cmpBits_spec _ _).2]; decide

example : bitsVal (predBits [false, true]) = 1 := by
  have h : bitsVal [false, true] = 2 := by decide
  have := bitsVal_predBits [false, true] (by omega)
  omega

example : MetaMathlibExt.ComplexityTheory.IsPolyTime canonF := isPolyTime_canonF

example : Rep (fun p : List Bool × List Bool => addBits p.1 p.2) := Rep.addBits

example (n : ℕ) : bitsVal (Computability.encodeNat n) = n := bitsVal_encodeNat n
