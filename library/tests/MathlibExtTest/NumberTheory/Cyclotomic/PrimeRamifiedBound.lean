/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Cyclotomic.PrimeRamifiedBound
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Tests for the ramified bound for prime exponents -/

namespace MathlibExtTest.NumberTheory.Cyclotomic.PrimeRamifiedBound

-- For `p = 3` the primes not congruent to `1` modulo `3` start `2, 3`, so `b = 1`, and the
-- first prime congruent to `1` modulo `3` is `7`.
example : Nat.nth (fun ρ => ρ.Prime ∧ ¬ Nat.ModEq 3 ρ 1) 1 = 3 ∧
    Nat.nth (fun ρ => ρ.Prime ∧ Nat.ModEq 3 ρ 1) 0 = 7 := by
  constructor
  · rw [show 1 = Nat.count (fun ρ => ρ.Prime ∧ ¬ Nat.ModEq 3 ρ 1) 3 by decide]
    exact Nat.nth_count ⟨Nat.prime_three, by decide⟩
  · rw [show 0 = Nat.count (fun ρ => ρ.Prime ∧ Nat.ModEq 3 ρ 1) 7 by decide]
    exact Nat.nth_count ⟨by decide, by decide⟩

-- p = 3 dividing x^3 - 1 with two prime factors: x ≥ 1 + 3 = 4 and x^3 ≥ 1 + 3^2 · 7 = 64.
-- Both are equalities at x = 4, where 4^3 - 1 = 3^2 · 7.
example {x : ℕ} (hx : 1 < x) (h3 : 3 ∣ x ^ 3 - 1) (hω : (x ^ 3 - 1).primeFactors.card = 2) :
    4 ≤ x ∧ 64 ≤ x ^ 3 := by
  have hb : Nat.nth (fun ρ => ρ.Prime ∧ ¬ Nat.ModEq 3 ρ 1) 1 = 3 := by
    rw [show 1 = Nat.count (fun ρ => ρ.Prime ∧ ¬ Nat.ModEq 3 ρ 1) 3 by decide]
    exact Nat.nth_count ⟨Nat.prime_three, by decide⟩
  have h7 : Nat.nth (fun ρ => ρ.Prime ∧ Nat.ModEq 3 ρ 1) 0 = 7 := by
    rw [show 0 = Nat.count (fun ρ => ρ.Prime ∧ Nat.ModEq 3 ρ 1) 7 by decide]
    exact Nat.nth_count ⟨by decide, by decide⟩
  obtain ⟨k, hk0, hk, h⟩ :=
    (MetaMathlibExt.prime_ramified_bound Nat.prime_three hx hb).2 (by decide) h3
  rw [hω] at hk
  obtain rfl : k = 1 := by omega
  simp only [le_refl, ite_true, Nat.sub_self, Finset.range_zero, Finset.prod_empty, hω,
    Nat.reduceSub, Finset.prod_range_one, h7] at h
  omega

-- p = 3 not dividing x^3 - 1 with one prime factor: x^3 ≥ 1 + 7 = 8, an equality at x = 2.
example {x : ℕ} (hx : 1 < x) (h3 : ¬ 3 ∣ x ^ 3 - 1) (hω : (x ^ 3 - 1).primeFactors.card = 1) :
    8 ≤ x ^ 3 := by
  have hb : Nat.nth (fun ρ => ρ.Prime ∧ ¬ Nat.ModEq 3 ρ 1) 1 = 3 := by
    rw [show 1 = Nat.count (fun ρ => ρ.Prime ∧ ¬ Nat.ModEq 3 ρ 1) 3 by decide]
    exact Nat.nth_count ⟨Nat.prime_three, by decide⟩
  have h7 : Nat.nth (fun ρ => ρ.Prime ∧ Nat.ModEq 3 ρ 1) 0 = 7 := by
    rw [show 0 = Nat.count (fun ρ => ρ.Prime ∧ Nat.ModEq 3 ρ 1) 7 by decide]
    exact Nat.nth_count ⟨by decide, by decide⟩
  obtain ⟨k, hk, h⟩ := (MetaMathlibExt.prime_ramified_bound Nat.prime_three hx hb).1 h3
  rw [hω] at hk
  obtain rfl : k = 0 := by omega
  simp only [zero_le, ite_true, Finset.range_zero, Finset.prod_empty, hω, Nat.sub_zero,
    Finset.prod_range_one, h7] at h
  omega

end MathlibExtTest.NumberTheory.Cyclotomic.PrimeRamifiedBound
