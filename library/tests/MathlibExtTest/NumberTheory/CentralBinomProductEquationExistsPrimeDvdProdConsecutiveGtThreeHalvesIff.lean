/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.CentralBinomProductEquationExistsPrimeDvdProdConsecutiveGtThreeHalvesIff

/-!
# Tests for a prime factor above `3m/2` in a product of consecutive integers
-/

namespace MathlibExtTest.NumberTheory.CentralBinomProductEquationThreeHalves

open Finset MetaMathlibExt

-- Two consecutive integers from `9` on have a prime factor above `3`.
example (n : ℕ) (hn : 9 ≤ n) : ∃ p, p.Prime ∧ p ∣ n * (n + 1) ∧ 3 < p := by
  obtain ⟨p, hp, hd, hlt⟩ := (exists_prime_dvd_prod_consecutive_gt_three_halves_iff n 2
    (by decide) (by omega)).2 (by simp only [ne_eq, Prod.mk.injEq]; omega)
  exact ⟨p, hp, by simpa [prod_range_succ] using hd, by omega⟩

-- For `m = 5`, the only exception among all `n > 5` is `n = 6`.
example (n : ℕ) (hn : 5 < n) :
    (∃ p, p.Prime ∧ p ∣ n * (n + 1) * (n + 2) * (n + 3) * (n + 4) ∧ 15 < 2 * p) ↔ n ≠ 6 := by
  simpa [prod_range_succ] using
    exists_prime_dvd_prod_consecutive_gt_three_halves_iff n 5 (by decide) hn

-- The three exceptional products have no prime factor above `3m/2`.
example : ¬ ∃ p, p.Prime ∧ p ∣ 3 * 4 ∧ 6 < 2 * p := by
  simpa [prod_range_succ] using
    exists_prime_dvd_prod_consecutive_gt_three_halves_iff 3 2 (by decide) (by decide)

example : ¬ ∃ p, p.Prime ∧ p ∣ 8 * 9 ∧ 6 < 2 * p := by
  simpa [prod_range_succ] using
    exists_prime_dvd_prod_consecutive_gt_three_halves_iff 8 2 (by decide) (by decide)

example : ¬ ∃ p, p.Prime ∧ p ∣ 6 * 7 * 8 * 9 * 10 ∧ 15 < 2 * p := by
  simpa [prod_range_succ] using
    exists_prime_dvd_prod_consecutive_gt_three_halves_iff 6 5 (by decide) (by decide)

-- The least possible `n = m + 1`, for a large `m`.
example : ∃ p, p.Prime ∧ p ∣ ∏ i ∈ range (10 ^ 9), (10 ^ 9 + 1 + i) ∧ 3 * 10 ^ 9 < 2 * p :=
  (exists_prime_dvd_prod_consecutive_gt_three_halves_iff _ _ (by norm_num) (by norm_num)).2
    (by norm_num)

-- The hypothesis `m < n` is needed: `1 * 2` has no prime factor above `3`.
example (p : ℕ) (hd : p ∣ ∏ i ∈ range 2, (1 + i)) : 2 * p ≤ 3 * 2 := by
  have := Nat.le_of_dvd (by decide) hd
  simp only [prod_range_succ, prod_range_zero] at this
  omega

end MathlibExtTest.NumberTheory.CentralBinomProductEquationThreeHalves
