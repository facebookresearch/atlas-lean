/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.DecimalDigitInsertion

open MetaMathlibExt

private abbrev insertionsAtMostTenMul (n : ℕ) : Finset ℕ :=
  let L := Nat.digits 10 n
  let S := (((Finset.range (L.length + 1)) ×ˢ Finset.range 10).filter
    fun p => ¬(p.1 = L.length ∧ p.2 = 0)).image fun p => Nat.ofDigits 10 (L.insertIdx p.1 p.2)
  S.filter (· ≤ 10 * n)

-- A positive digit smaller than the original leading digit gives a new leading digit.
example : (insertionsAtMostTenMul 8).card = 8 := by decide
example : (Nat.digits 10 8).sum = 8 := by decide

-- The zero in the middle contributes no smaller digit, and inserting a leading zero is forbidden.
example : insertionsAtMostTenMul 101 = {1001, 1010} := by decide
example : (Nat.digits 10 101).sum = 2 := by decide

-- Equal inserted and original digits can give the same result at several positions.
example : insertionsAtMostTenMul 1222 = {10222, 11222, 12022, 12122, 12202, 12212, 12220} := by
  decide
example : (Nat.digits 10 1222).sum = 7 := by decide

example : (insertionsAtMostTenMul 101).card = (Nat.digits 10 101).sum :=
  card_digitInsertion_le_ten_mul_eq_digitSum 101 (by decide)
