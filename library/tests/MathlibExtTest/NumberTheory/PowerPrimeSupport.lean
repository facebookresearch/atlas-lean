/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PowerPrimeSupport

open MathlibExt.NumberTheory.ErdosProblem1214Wanted

-- The base one gives all primes, since every prime divides zero.
example (x : ℕ) (hx : 1 ≤ x)
    (h : ∀ n : ℕ, 1 ≤ n → {p : ℕ | p.Prime ∧ p ∣ x ^ n - 1} = {p : ℕ | p.Prime}) :
    x = 1 := by
  apply conjecture_holds x 1 hx le_rfl
  intro n hn
  simpa using h n hn

-- The bases 3 and 9 agree at exponent one (both supports are {2}).
-- A distinguishing exponent must occur later, even for these dependent bases.
example : ∃ n : ℕ, 2 ≤ n ∧ {p : ℕ | p.Prime ∧ p ∣ 3 ^ n - 1} ≠
    {p : ℕ | p.Prime ∧ p ∣ 9 ^ n - 1} := by
  by_contra! h
  apply (by decide : (3 : ℕ) ≠ 9)
  apply conjecture_holds 3 9 (by decide) (by decide)
  intro n hn
  rcases eq_or_lt_of_le hn with rfl | hn'
  · ext p
    change (p.Prime ∧ p ∣ 2) ↔ (p.Prime ∧ p ∣ 2 ^ 3)
    exact and_congr_right fun hp => ⟨fun hd => dvd_pow hd (by decide), hp.dvd_of_dvd_pow⟩
  · exact h n hn'
