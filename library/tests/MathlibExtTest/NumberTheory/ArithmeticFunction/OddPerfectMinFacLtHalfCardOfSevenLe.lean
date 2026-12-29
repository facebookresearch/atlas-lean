/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectMinFacLtHalfCardOfSevenLe
import Mathlib.Tactic.Linarith

namespace MathlibExtTest.NumberTheory.ArithmeticFunction.OddPerfectMinFacLtHalfCardOfSevenLe

open MetaMathlibExt

-- In natural numbers the bound says there are at least `2 p + 2` distinct prime divisors.
example (N : ℕ) (hodd : Odd N) (hperf : N.Perfect) (h7 : 7 ≤ N.minFac) :
    2 * N.minFac + 2 ≤ N.primeFactors.card := by
  have h := oddPerfect_minFac_lt_card_sub_one_div_two_of_seven_le N hodd hperf h7
  have h' : ((2 * N.minFac + 1 : ℕ) : ℚ) < N.primeFactors.card := by push_cast; linarith
  have : 2 * N.minFac + 1 < N.primeFactors.card := by exact_mod_cast h'
  omega

-- A smallest prime divisor `7` forces at least `16` distinct prime divisors.
example (N : ℕ) (hodd : Odd N) (hperf : N.Perfect) (h7 : N.minFac = 7) :
    16 ≤ N.primeFactors.card := by
  have h := oddPerfect_minFac_lt_card_sub_one_div_two_of_seven_le N hodd hperf h7.ge
  rw [h7] at h
  have h' : ((15 : ℕ) : ℚ) < N.primeFactors.card := by push_cast at h ⊢; linarith
  have : 15 < N.primeFactors.card := by exact_mod_cast h'
  omega

end MathlibExtTest.NumberTheory.ArithmeticFunction.OddPerfectMinFacLtHalfCardOfSevenLe
