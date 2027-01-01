/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectPrimeReciprocalSumOddPerfectAbundancySupLeOfGcdFifteen
import Mathlib.Tactic.Linarith

/-! # Surplus bounds for odd perfect numbers in each gcd class -/

open MathlibExt.NumberTheory.PrimitiveNondeficientWanted MetaMathlibExt

example (n : ℕ) (ho : Odd n) (hp : n.Perfect) (hg : Nat.gcd 15 n = 1) :
    abundancySup n - 2 ≤ 14754 / 1000000 := by
  have h := (oddPerfect_abundancySup_le_of_gcd_fifteen n ho hp).1 hg
  linarith

example (n : ℕ) (ho : Odd n) (hp : n.Perfect) (hg : Nat.gcd 15 n = 3) :
    abundancySup n - 2 ≤ 96234 / 1000000 := by
  have h := (oddPerfect_abundancySup_le_of_gcd_fifteen n ho hp).2.1 hg
  linarith

example (n : ℕ) (ho : Odd n) (hp : n.Perfect) (hg : Nat.gcd 15 n = 5) :
    abundancySup n - 2 ≤ 31002 / 1000000 := by
  have h := (oddPerfect_abundancySup_le_of_gcd_fifteen n ho hp).2.2.1 hg
  linarith

example (n : ℕ) (ho : Odd n) (hp : n.Perfect) (hg : Nat.gcd 15 n = 15) :
    abundancySup n - 2 ≤ 165439 / 1000000 := by
  have h := (oddPerfect_abundancySup_le_of_gcd_fifteen n ho hp).2.2.2 hg
  linarith
