/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LargeZsigmondyPrimesExistsIsLargeZsigmondyPrimeOfNotMem

/-!
# Tests for large Zsigmondy primes outside six exponents

Concrete instances across the exponent ranges the proof treats separately (`n = 3`, `n = 22`,
prime powers, the small exceptional list and large exponents), and corollaries extracting a
primitive prime divisor that is large.
-/

namespace MathlibExtTest.NumberTheory.LargeZsigmondyPrimesExistsIsLargeZsigmondyPrimeOfNotMem

open MetaMathlibExt

-- `n = 3` with `(a, b) = (2, 1)`: the large Zsigmondy prime is `7`.
example : ∃ p, IsLargeZsigmondyPrime 2 1 3 p :=
  exists_isLargeZsigmondyPrime_of_not_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide)

-- `n = 22` with `b > 1`.
example : ∃ p, IsLargeZsigmondyPrime 5 3 22 p :=
  exists_isLargeZsigmondyPrime_of_not_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide)

-- A prime-power exponent, `n = 16`.
example : ∃ p, IsLargeZsigmondyPrime 3 2 16 p :=
  exists_isLargeZsigmondyPrime_of_not_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide)

-- An exponent from the small exceptional list of the crude bound, `n = 30`.
example : ∃ p, IsLargeZsigmondyPrime 7 4 30 p :=
  exists_isLargeZsigmondyPrime_of_not_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide)

-- A large exponent, `n = 210`.
example : ∃ p, IsLargeZsigmondyPrime 2 1 210 p :=
  exists_isLargeZsigmondyPrime_of_not_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide)

-- Corollary: `aⁿ - bⁿ` has a prime divisor `p`, dividing no earlier term, with `p² ∣ aⁿ - bⁿ`
-- or `p > n + 1`.
example {a b n : ℕ} (hb : 0 < b) (hba : b < a) (hcop : a.Coprime b) (hn : 1 < n)
    (hn' : n ∉ ({2, 4, 6, 10, 12, 18} : Finset ℕ)) :
    ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ (a : ℤ) ^ n - (b : ℤ) ^ n ∧
      (∀ m, 1 ≤ m → m < n → ¬ (p : ℤ) ∣ (a : ℤ) ^ m - (b : ℤ) ^ m) ∧
      ((p : ℤ) ^ 2 ∣ (a : ℤ) ^ n - (b : ℤ) ^ n ∨ n + 1 < p) := by
  obtain ⟨p, hp, hlarge⟩ := exists_isLargeZsigmondyPrime_of_not_mem hb hba hcop hn hn'
  exact ⟨p, hp.prime, hp.dvd, fun m hm hmn => hp.not_dvd_of_lt hm hmn, hlarge⟩

-- Corollary: for `2ⁿ - 1` with `n` odd and `n > 1`, there is a prime divisor `p > n + 1` or
-- one whose square divides `2ⁿ - 1`.
example {n : ℕ} (hn : 1 < n) (hodd : Odd n) :
    ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ 2 ^ n - 1 ∧ ((p : ℤ) ^ 2 ∣ 2 ^ n - 1 ∨ n + 1 < p) := by
  have hn' : n ∉ ({2, 4, 6, 10, 12, 18} : Finset ℕ) := by
    obtain ⟨k, rfl⟩ := hodd
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  obtain ⟨p, hp, hlarge⟩ := exists_isLargeZsigmondyPrime_of_not_mem (a := 2) (b := 1)
    (by norm_num) (by norm_num) (by norm_num) hn hn'
  refine ⟨p, hp.prime, by simpa using hp.dvd, by simpa using hlarge⟩

end MathlibExtTest.NumberTheory.LargeZsigmondyPrimesExistsIsLargeZsigmondyPrimeOfNotMem
