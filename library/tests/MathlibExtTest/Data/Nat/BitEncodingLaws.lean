/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Data.Nat.BitEncodingLaws

/-! # Big-endian bit encoding law tests -/

example (bits : List Bool) :
    Nat.ofBitsBE (true :: bits) = 2 ^ bits.length + Nat.ofBitsBE bits := by
  simpa using Nat.ofBitsBE_cons true bits

example :
    Nat.ofBitsBE ([true, false] ++ [false, true, true]) = 2 * 2 ^ 3 + 3 :=
  Nat.ofBitsBE_append [true, false] [false, true, true]

example : Nat.ofBitsBE ([true, false] ++ [false, true, true]) = 19 := by decide
example : Nat.ofBitsBE ([true, false] ++ []) = 2 := by decide

-- The high part must be shifted by the length of the low part.
example : Nat.ofBitsBE ([true, false] ++ [false, true, true]) ≠ 2 + 3 := by decide

example :
    Nat.toBitsBE (2 + 3) 45 = Nat.toBitsBE 2 (45 >>> 3) ++ Nat.toBitsBE 3 45 :=
  Nat.toBitsBE_add 2 3 45

example : Nat.toBitsBE 5 45 = [false, true, true, false, true] := by decide

example (n : Nat) : Nat.toBitsBE 0 (n % 2 ^ 0) = Nat.toBitsBE 0 n :=
  Nat.toBitsBE_mod 0 n

example : Nat.toBitsBE 3 (45 % 2 ^ 3) = Nat.toBitsBE 3 45 :=
  Nat.toBitsBE_mod 3 45
