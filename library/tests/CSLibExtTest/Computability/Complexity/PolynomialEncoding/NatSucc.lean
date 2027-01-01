/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PolynomialEncoding.NatSucc

/-!
# Tests of the successor on binary numerals

The bit-string successor agrees with the successor of natural numbers, and it is a raw
implementation for the typed combinators.
-/

open Cslib.Complexity.PolynomialEncoding.Fueled

-- Little-endian numerals: `3 = 11₂` and `4 = 001₂`.
example : succBits [true, true] = [false, false, true] := by decide

example : succBits [] = [true] := by decide

example (n : ℕ) : succBits (Computability.encodeNat n) = Computability.encodeNat (n + 1) :=
  succBits_encodeNat n

example : Rep (fun n : ℕ => n + 1) := Rep.succ

-- The size of a successor grows by at most one bit.
example : (8 : ℕ).size = (7 : ℕ).size + 1 := by decide

example (n : ℕ) : (n + 1).size ≤ n.size + 1 := size_succ_le n
