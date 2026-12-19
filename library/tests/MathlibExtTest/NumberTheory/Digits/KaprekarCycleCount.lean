/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.KaprekarCycleCount
import Mathlib.Tactic.NormNum

/-!
# Checks for the Kaprekar cycle count

Base five tests the antipodal fixed point; base nine includes a cycle formed from
classes of different additive orders.
-/

open MetaMathlibExt

example : ((kaprekarFourDigitStates 5).filter fun d =>
    Function.minimalPeriod (kaprekarFourDigitStep 5) d = 1).card = 1 := by
  have h5 : projectiveOrderTwo 5 = 2 :=
    projectiveOrderTwo_eq_of (by decide) (by decide) (by decide)
  have hd : (5 : ℕ).divisors = {1, 5} := by decide
  have ht : Nat.totient 5 = 4 := by decide
  have h := kaprekar_card_minimalPeriod_eq 5 (by decide) (by decide) 1 (by decide)
  norm_num [hd, h5, ht, Finset.sum_filter] at h
  simpa only [Function.minimalPeriod_eq_one_iff_isFixedPt] using h

example : ((kaprekarFourDigitStates 9).filter fun d =>
    Function.minimalPeriod (kaprekarFourDigitStep 9) d = 3).card = 6 := by
  have h3 : projectiveOrderTwo 3 = 1 :=
    projectiveOrderTwo_eq_of (by decide) (by decide) (by decide)
  have hd : (9 : ℕ).divisors = {1, 3, 9} := by decide
  have hi : (((3 : ℕ).divisors ×ˢ (3 : ℕ).divisors).filter
      fun p => p.1 < p.2 ∧ Nat.lcm p.1 p.2 = 3) = {(1, 3)} := by decide
  have ht : Nat.totient 9 = 6 := by decide
  have ht' : Nat.totient 3 = 2 := by decide
  have h := kaprekar_card_minimalPeriod_eq 9 (by decide) (by decide) 3 (by decide)
  norm_num [hi, hd, h3, projectiveOrderTwo_examples.2.1, ht, ht', Finset.sum_filter] at h
  exact h

-- In base seventeen, two different projective four-cycles contribute sixteen cross pairs;
-- each of the same-cycle contributions has four further full-period pairs.
example : ((kaprekarFourDigitStates 17).filter fun d =>
    Function.minimalPeriod (kaprekarFourDigitStep 17) d = 4).card = 24 := by
  have hd : (17 : ℕ).divisors = {1, 17} := by decide
  have ht : Nat.totient 17 = 16 := by decide
  have hi : (((4 : ℕ).divisors ×ˢ (4 : ℕ).divisors).filter
      fun p => p.1 < p.2 ∧ Nat.lcm p.1 p.2 = 4) = {(1, 4), (2, 4)} := by decide
  have h := kaprekar_card_minimalPeriod_eq 17 (by decide) (by decide) 4 (by decide)
  norm_num [hi, hd, ht, projectiveOrderTwo_examples.2.2.2, Finset.sum_filter] at h
  exact h
