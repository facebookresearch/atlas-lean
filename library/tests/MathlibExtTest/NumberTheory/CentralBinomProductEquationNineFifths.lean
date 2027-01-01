/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import MathlibExt.NumberTheory.CentralBinomProductEquationNineFifths

/-!
# Tests for a prime factor above `9m/5` in a product of consecutive integers
-/

namespace MathlibExtTest.NumberTheory.CentralBinomProductEquationNineFifths

open Finset MetaMathlibExt

-- Three consecutive integers from `147` on have a prime factor above `5`.
example (n : ℕ) (hn : 147 ≤ n) : ∃ p, p.Prime ∧ p ∣ n * (n + 1) * (n + 2) ∧ 5 < p := by
  obtain ⟨p, hp, hd, hlt⟩ :=
    exists_prime_dvd_prod_consecutive_gt_nine_fifths n 3 (by decide) (by omega) (by omega)
  exact ⟨p, hp, by simpa [prod_range_succ] using hd, by omega⟩

-- Four consecutive integers from `146` on have a prime factor above `7`.
example (n : ℕ) (hn : 146 ≤ n) :
    ∃ p, p.Prime ∧ p ∣ n * (n + 1) * (n + 2) * (n + 3) ∧ 7 < p := by
  obtain ⟨p, hp, hd, hlt⟩ :=
    exists_prime_dvd_prod_consecutive_gt_nine_fifths n 4 (by decide) (by omega) (by omega)
  exact ⟨p, hp, by simpa [prod_range_succ] using hd, by omega⟩

-- The least possible `n = m + 1`, for a large `m`.
example : ∃ p, p.Prime ∧ p ∣ ∏ i ∈ range (10 ^ 9), (10 ^ 9 + 1 + i) ∧ 9 * 10 ^ 9 < 5 * p :=
  exists_prime_dvd_prod_consecutive_gt_nine_fifths _ _ (by norm_num) (by norm_num) (by norm_num)

-- The hypothesis `n + m ≥ 150` is needed: no prime above `113` divides `64 * 65 * ⋯ * 126`.
example (p : ℕ) (hp : p.Prime) (hd : p ∣ ∏ i ∈ range 63, (64 + i)) : 5 * p ≤ 9 * 63 := by
  obtain ⟨i, hi, hpi⟩ := (hp.prime.dvd_finsetProd_iff _).1 hd
  have hle := Nat.le_of_dvd (by omega) hpi
  rw [mem_range] at hi
  by_contra! hlt
  have hp126 : p ≤ 126 := by omega
  have hp113 : 113 < p := by omega
  interval_cases p <;> norm_num at hp

end MathlibExtTest.NumberTheory.CentralBinomProductEquationNineFifths
