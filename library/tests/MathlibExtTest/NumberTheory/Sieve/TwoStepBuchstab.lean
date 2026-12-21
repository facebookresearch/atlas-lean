/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Sieve.BuchstabExponentBounds
import MathlibExt.NumberTheory.Sieve.TwoStepBuchstab
import Mathlib.Tactic.NormNum

open MetaMathlibExt.Buchstab Finset

-- Repeated entries, a repeated prime factor, zero and the unit.
example : siftedCount ({0, 1, 2, 4, 4, 8} : Multiset ℕ) 1 = 5 := by
  rw [siftedCount_eq_card_filter_minFac]
  decide

example : siftedCount (sieveQuotients ({0, 1, 2, 4, 4, 8} : Multiset ℕ) 2) 1 = 4 := by
  rw [siftedCount_eq_card_filter_minFac]
  decide

-- An upper square endpoint cannot be included: 4 survives sieving at 1.
example : siftedCount ({4} : Multiset ℕ) 1 = 1 := by
  rw [siftedCount_eq_card_filter_minFac]
  decide

-- Both copies of 40 contribute at p = 5 and q = 2; another factor 2 remains.
example : siftedCount (sieveQuotients ({40, 40, 41} : Multiset ℕ) (5 * 2)) (2 - 1) = 2 := by
  rw [siftedCount_eq_card_filter_minFac]
  decide

-- A cofactor 1 can contribute when the input is not restricted to one square window.
-- The positive term for n = 6 = 3 * 2 is omitted by the constraint 3 * 2² < 10.
example : siftedCount (sieveQuotients ({6} : Multiset ℕ) (3 * 2)) (2 - 1) = 1 ∧
    ¬ (3 : ℕ) * 2 ^ 2 < 10 := by
  rw [siftedCount_eq_card_filter_minFac]
  decide

example (E : Multiset ℕ) (hE : ∀ n ∈ E, 3 < n ∧ n < 10) :
    siftedCount E 1 + (∑ p ∈ (Ioc 1 3).filter Nat.Prime,
        ∑ q ∈ ((Ioc 1 (p - 1)).filter Nat.Prime).filter (fun q => p * q ^ 2 < 10),
          siftedCount (sieveQuotients E (p * q)) (q - 1)) ≤
      (E.filter Nat.Prime).card +
        ∑ p ∈ (Ioc 1 3).filter Nat.Prime, siftedCount (sieveQuotients E p) 1 := by
  apply truncated_two_step_le E (fun _ => 1) (by decide) (by decide) hE (by decide)
  exact fun p hp => (mem_filter.mp hp).2.one_lt

-- The threshold equality at the first stopping point is allowed.
example : |((9 / 20 : ℝ) + 1 / 20) - (1 - ((9 / 20 : ℝ) + 1 / 20) - 1 / 20)| ≤
    2 * (21 / 40 : ℝ) - 1 := by
  have h := abs_sub_exponents_le (h := 1) (k := 1)
    (a := fun _ => (1 / 20 : ℝ)) (α := 9 / 20) (θ := 21 / 40)
    (by decide) (by norm_num) (by norm_num) (by intros; norm_num)
    (by intros; exact le_rfl) (by intros; norm_num) (by intro; norm_num) (by norm_num)
  simpa only [Finset.sum_range_one] using h
