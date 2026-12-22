/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PublicKey.Paillier
public import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for Paillier encryption

* `(1 + 5)³ = 216 ≡ 16 = 1 + 3 · 5` modulo `25`.
* For `N = 3`, `φ(3) = 2` is coprime to `3`; encrypting `m = 2` with the coins `r = 2` gives
  `(1 + 3)² · 2³ = 128 ≡ 2` modulo `9`, and decryption returns `2`.
* `N = 35 = 5 · 7` is a modulus of the DCR assumption: `5` and `7` are distinct odd primes with
  three binary digits each, so the scheme for `35` is correct.
* For `N = 9`, `φ(9) = 6` is not coprime to `9`, and decryption fails: the encryption of `1` with
  the coins `1` is `10`, `10⁶ ≡ 55 = 1 + 6 · 9` modulo `81`, and decryption returns
  `6 · 6⁻¹ = gcd(6, 9) = 3` in `ℤ₉`, not `1`.
* For `N = 3`, the Paillier isomorphism sends `(1, 1)` to `1 + 3 = 4` modulo `9`.
-/

@[expose] public section

namespace Cslib.Crypto.PublicKey.PaillierTests

open Cslib.Crypto.PublicKey.Paillier

/-- `(1 + 5)³ = 1 + 3 · 5` modulo `25`. -/
example : ((onePlusN 5 ^ 3 : (ZMod ((5 : ℕ+) ^ 2 : ℕ))ˣ) : ZMod ((5 : ℕ+) ^ 2 : ℕ)) = 16 := by
  decide

/-- The unit `2` modulo `9`. -/
def coins : (ZMod ((3 : ℕ+) ^ 2 : ℕ))ˣ := ZMod.unitOfCoprime 2 (by decide)

/-- Encrypting `2` with the coins `2` for `N = 3` gives `2` modulo `9`. -/
example : ((encrypt 3 2 coins : (ZMod ((3 : ℕ+) ^ 2 : ℕ))ˣ) : ZMod ((3 : ℕ+) ^ 2 : ℕ)) = 2 := by
  decide

/-- Decrypting it with `φ(3) = 2` returns `2`. -/
example : decrypt 3 2 (encrypt 3 2 coins) = 2 :=
  decrypt_encrypt 3 (by decide) 2 coins

/-- `35 = 5 · 7` is coprime to its totient `24`. -/
theorem coprime_35 : Nat.Coprime 35 (35 : ℕ).totient :=
  coprime_totient_of_prime_mul_prime (p := 5) (q := 7) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide)

/-- The Paillier scheme for the DCR modulus `35 = 5 · 7` is correct. -/
example : (scheme 35).Correct :=
  scheme_correct_of_prime_mul_prime 35 (p := 5) (q := 7) rfl (by norm_num) (by norm_num)
    (by norm_num) (by decide) (by decide) (by decide)

/-- Without `gcd(N, φ(N)) = 1`, decryption can fail: for `N = 9`, decrypting the encryption of
`1` with the coins `1` and the secret key `φ(9) = 6` returns `3`. -/
example : decrypt 9 6 (encrypt 9 1 1) = 3 := by
  have hL : ((((encrypt 9 1 1 ^ 6 : (ZMod ((9 : ℕ+) ^ 2 : ℕ))ˣ) : ZMod ((9 : ℕ+) ^ 2 : ℕ)).val -
      1) / ((9 : ℕ+) : ℕ) : ℕ) = 6 := by decide
  rw [decrypt, hL, ZMod.mul_inv_eq_gcd]
  decide

/-- For `N = 3`, the Paillier isomorphism sends `(1, 1)` to `1 + 3 = 4` modulo `9`. -/
example :
    ((unitsEquiv 3 (by decide) (Multiplicative.ofAdd 1, unitsMod 3 1) :
      (ZMod ((3 : ℕ+) ^ 2 : ℕ))ˣ) : ZMod ((3 : ℕ+) ^ 2 : ℕ)) = 4 := by
  rw [← encrypt_eq_unitsEquiv]
  decide

end Cslib.Crypto.PublicKey.PaillierTests
