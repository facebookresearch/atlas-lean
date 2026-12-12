/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PublicKey.RSA.SharedPrime
public import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for RSA moduli sharing a prime

* The keys with primes `3, 5` and `3, 7` share the prime `3`: by `Key.gcd_n_eq_of_shared_prime`,
  the gcd of their moduli `15` and `21` is `3`, and dividing by it gives `5` and `7`, as direct
  computation confirms.
* The shared prime may be either prime of a key: the key with primes `5, 3`, in this order, gives
  the same result against the key with primes `3, 7`.
* The textbook key with primes `61, 53` and a key with primes `61, 59` have moduli `3233` and
  `3599`, whose gcd `61` factors both.
* The hypothesis `q₁ ≠ q₂` is needed: the keys with primes `3, 5` and `5, 3` meet every other
  hypothesis with `p = 3` and `q₁ = q₂ = 5`, but both moduli are `15`, whose gcd is `15`, not `3`.
-/

@[expose] public section

namespace Cslib.Crypto.PublicKey.RSA.SharedPrimeTests

open Cslib.Crypto.PublicKey

/-- The key with primes `3` and `5` (modulus `15`) and exponents `e = d = 3`, so `e * d = 9`. -/
def key35 : RSA.Key where
  p := 3
  q := 5
  hp := by norm_num
  hq := by norm_num
  hpq := by decide
  e := 3
  d := 3
  hed_p := by decide
  hed_q := by decide

/-- The key with primes `3` and `7` (modulus `21`) and exponents `e = d = 5`, so `e * d = 25`. -/
def key37 : RSA.Key where
  p := 3
  q := 7
  hp := by norm_num
  hq := by norm_num
  hpq := by decide
  e := 5
  d := 5
  hed_p := by decide
  hed_q := by decide

/-- The key with primes `5` and `3`, in this order (modulus `15`), and exponents `e = d = 3`. -/
def key53 : RSA.Key where
  p := 5
  q := 3
  hp := by norm_num
  hq := by norm_num
  hpq := by decide
  e := 3
  d := 3
  hed_p := by decide
  hed_q := by decide

/-- The textbook key with primes `61` and `53` (modulus `3233`), `e = 17` and `d = 2753`. -/
def key6153 : RSA.Key where
  p := 61
  q := 53
  hp := by norm_num
  hq := by norm_num
  hpq := by decide
  e := 17
  d := 2753
  hed_p := by decide
  hed_q := by decide

/-- A key with primes `61` and `59` (modulus `3599`), `e = 7` and `d = 1243`, so
`e * d = 8701 = 5 * 1740 + 1`, where `1740 = lcm 60 58`. -/
def key6159 : RSA.Key where
  p := 61
  q := 59
  hp := by norm_num
  hq := by norm_num
  hpq := by decide
  e := 7
  d := 1243
  hed_p := by decide
  hed_q := by decide

example : key35.n = 15 ∧ key37.n = 21 ∧ key53.n = 15 ∧ key6153.n = 3233 ∧ key6159.n = 3599 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The keys `3 * 5` and `3 * 7` share the prime `3`: the gcd of their moduli is `3`, and dividing
by it gives `5` and `7`. -/
example : Nat.gcd key35.n key37.n = 3 ∧ key35.n / Nat.gcd key35.n key37.n = 5 ∧
    key37.n / Nat.gcd key35.n key37.n = 7 :=
  RSA.Key.gcd_n_eq_of_shared_prime (by norm_num) (by norm_num) (by norm_num) rfl rfl (by decide)

/-- Direct computation agrees. -/
example : Nat.gcd 15 21 = 3 ∧ 15 / 3 = 5 ∧ 21 / 3 = 7 := by decide

/-- The key `5 * 3` lists the shared prime `3` second; the theorem applies all the same, since
its modulus is `3 * 5`. -/
example : Nat.gcd key53.n key37.n = 3 ∧ key53.n / Nat.gcd key53.n key37.n = 5 ∧
    key37.n / Nat.gcd key53.n key37.n = 7 :=
  RSA.Key.gcd_n_eq_of_shared_prime (by norm_num) (by norm_num) (by norm_num) rfl rfl (by decide)

/-- The moduli `3233 = 61 * 53` and `3599 = 61 * 59` have gcd `61`, which factors both. -/
example : Nat.gcd key6153.n key6159.n = 61 ∧ key6153.n / Nat.gcd key6153.n key6159.n = 53 ∧
    key6159.n / Nat.gcd key6153.n key6159.n = 59 :=
  RSA.Key.gcd_n_eq_of_shared_prime (by norm_num) (by norm_num) (by norm_num) rfl rfl (by decide)

/-- Without `q₁ ≠ q₂` the conclusion fails: the keys `3 * 5` and `5 * 3` meet the other hypotheses
with `p = 3` and `q₁ = q₂ = 5`, but the gcd of their moduli is `15`, not `3`. -/
example : (3 : ℕ).Prime ∧ (5 : ℕ).Prime ∧ key35.n = 3 * 5 ∧ key53.n = 3 * 5 ∧
    Nat.gcd key35.n key53.n = 15 :=
  ⟨by norm_num, by norm_num, rfl, rfl, by decide⟩

end Cslib.Crypto.PublicKey.RSA.SharedPrimeTests
