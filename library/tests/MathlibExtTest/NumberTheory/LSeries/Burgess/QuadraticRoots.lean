/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LSeries.Burgess.QuadraticRoots

open Finset

-- The discriminant of X² − 1 is 4. At 2 there can be four roots.
example (m : ℕ) : ((range (2 ^ m)).filter fun x : ℕ =>
    (2 : ℤ) ^ m ∣ (x : ℤ) ^ 2 - 1).card ≤ 4 := by
  obtain ⟨d, _, hd, h⟩ := Int.card_quadratic_mod_prime_pow Nat.prime_two 1 0 (-1) m
  have hle : d ≤ 1 := by
    by_contra! hn
    have h₄ := dvd_trans (pow_dvd_pow (2 : ℤ) (show 4 ≤ 2 * d by omega)) hd
    revert h₄
    decide
  have hb : 2 * 2 ^ d ≤ 4 :=
    Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) hle)
  simpa [sub_eq_add_neg] using h.trans hb

-- The same estimate applies to a linear congruence.
example (p m : ℕ) (hp : p.Prime) : ((range (p ^ m)).filter fun x : ℕ =>
    (p : ℤ) ^ m ∣ (x : ℤ) + 3).card ≤ 2 := by
  obtain ⟨d, _, hd, h⟩ := Int.card_quadratic_mod_prime_pow hp 0 1 3 m
  have hd₀ : d = 0 := by
    by_contra hn
    have h₁ := dvd_trans (dvd_pow_self (p : ℤ) (show 2 * d ≠ 0 by omega)) hd
    exact hp.ne_one (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp (by simpa using h₁)))
  simpa [hd₀] using h
