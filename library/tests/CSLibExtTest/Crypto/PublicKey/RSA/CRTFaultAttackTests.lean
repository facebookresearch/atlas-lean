/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PublicKey.RSA.CRTFaultAttack
public import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for the fault attack on RSA-CRT signing

The key has primes `11` and `13`, modulus `N = 143`, and exponents `e = 7` and `d = 103`, built
from the totient condition `7 * 103 = 721 ≡ 1` modulo `φ(143) = 120`; `u = 6` inverts `13` modulo
`11`. The message is `h = 5` unless stated otherwise.

* RSA-CRT signing of `5`: the halves are `5 ^ 3 % 11 = 4` and `5 ^ 7 % 13 = 8`, and their
  recombination is `125 = 5 ^ 103 % 143`, the RSA-CRT decryption of `5`, by `Key.crt_fault_attack`
  and by direct computation.
* A fault in the half modulo `11`, `x_p = 5` instead of `4`, gives the faulty output `60`, and
  `gcd (60 ^ 7 - 5, 143) = 13`, by the theorem and by direct computation. Another inverse of `13`
  modulo `11`, `u = 17`, gives the same output and the same gcd.
* The message need not be coprime to `N`: for `h = 22`, a multiple of `11`, the correct halves are
  `0` and `9`, and the faulty half `x_p = 1` still gives the gcd `13`.
* Without a fault, the gcd is `143`, not `13`; with a fault in the half modulo `13` instead
  (`x_q = 9` instead of `8`), it is `11`. So the hypotheses on the halves are needed.
* The correctness claim needs odd primes: for the key with primes `2` and `3` and `e = d = 3`, the
  half modulo `2` of `h = 2` is `2 ^ (3 % 1) % 2 = 1`, and the recombination is `5`, not
  `2 ^ 3 % 6 = 2`. The gcd claim holds there all the same (`Key.gcd_garner_pow_sub_eq_q`):
  `gcd (5 ^ 3 - 2, 6) = 3`.
-/

@[expose] public section

namespace Cslib.Crypto.PublicKey.RSA.CRTFaultAttackTests

open Cslib.Crypto.PublicKey

/-- The key with primes `11` and `13` (modulus `143`) and exponents `e = 7` and `d = 103`, built
from `7 * 103 ≡ 1` modulo `φ(143) = 120`. -/
def key : RSA.Key :=
  RSA.Key.ofTotient 11 13 7 103 (by norm_num) (by norm_num) (by decide) (by
    rw [Nat.totient_mul (by norm_num), Nat.totient_prime (by norm_num),
      Nat.totient_prime (by norm_num)]
    decide)

/-- `6` inverts `13` modulo `11`: `13 * 6 = 78 = 7 * 11 + 1`. -/
theorem hu : (key.q : ℤ) * 6 ≡ 1 [ZMOD key.p] := by decide

/-- `17` is another inverse of `13` modulo `11`. -/
theorem hu17 : (key.q : ℤ) * 17 ≡ 1 [ZMOD key.p] := by decide

/-! ### Correct RSA-CRT signing -/

example : ((key.garner 6 (5 ^ (key.d % (key.p - 1)) % key.p) (5 ^ (key.d % (key.q - 1)) % key.q) :
    ℤ) : ZMod key.n) = key.crtDecrypt (key.d % (key.p - 1)) (key.d % (key.q - 1)) 5 :=
  (key.crt_fault_attack (by decide) (by decide) hu 5).1.1

example : key.garner 6 (5 ^ (key.d % (key.p - 1)) % key.p) (5 ^ (key.d % (key.q - 1)) % key.q) =
    5 ^ key.d % key.n :=
  (key.crt_fault_attack (by decide) (by decide) hu 5).1.2

example : (5 : ℤ) ^ (key.d % (key.p - 1)) % key.p = 4 ∧
    (5 : ℤ) ^ (key.d % (key.q - 1)) % key.q = 8 ∧
    key.garner 6 4 8 = 125 ∧ (5 : ℤ) ^ key.d % key.n = 125 := by
  decide

/-! ### A fault in the half modulo `p` -/

example : Int.gcd (key.garner 6 5 8 ^ key.e - 5) key.n = 13 :=
  (key.crt_fault_attack (by decide) (by decide) hu 5).2 5 8 (by decide) (by decide)

example : key.garner 6 5 8 = 60 ∧ Int.gcd (60 ^ 7 - 5) 143 = 13 := by decide

example : key.garner 17 5 8 = 60 ∧ Int.gcd (key.garner 17 5 8 ^ key.e - 5) key.n = 13 :=
  ⟨by decide, (key.crt_fault_attack (by decide) (by decide) hu17 5).2 5 8 (by decide) (by decide)⟩

/-! ### A message that is not coprime to the modulus -/

example : (22 : ℤ) ^ (key.d % (key.p - 1)) % key.p = 0 ∧
    (22 : ℤ) ^ (key.d % (key.q - 1)) % key.q = 9 := by
  decide

example : Int.gcd (key.garner 6 1 9 ^ key.e - 22) key.n = 13 :=
  (key.crt_fault_attack (by decide) (by decide) hu 22).2 1 9 (by decide) (by decide)

/-! ### The hypotheses on the halves are needed -/

-- Without a fault, `σ ^ e - h` is divisible by the whole modulus.
example : Int.gcd (key.garner 6 4 8 ^ key.e - 5) key.n = 143 := by decide

-- A fault in the half modulo `q` reveals `p` instead.
example : Int.gcd (key.garner 6 4 9 ^ key.e - 5) key.n = 11 := by decide

/-! ### Odd primes are needed for correctness -/

/-- The key with primes `2` and `3` (modulus `6`) and exponents `e = d = 3`. -/
def key23 : RSA.Key where
  p := 2
  q := 3
  hp := by norm_num
  hq := by norm_num
  hpq := by decide
  e := 3
  d := 3
  hed_p := by decide
  hed_q := by decide

-- With `p = 2`, the half modulo `2` of `h = 2` is `1`, and the recombination is not `h ^ d % N`.
example : (2 : ℤ) ^ (key23.d % (key23.p - 1)) % key23.p = 1 ∧
    key23.garner 1 (2 ^ (key23.d % (key23.p - 1)) % key23.p)
      (2 ^ (key23.d % (key23.q - 1)) % key23.q) = 5 ∧
    (2 : ℤ) ^ key23.d % key23.n = 2 := by
  decide

-- The gcd claim does not need odd primes.
example : Int.gcd (key23.garner 1 1 2 ^ key23.e - 2) key23.n = 3 :=
  key23.gcd_garner_pow_sub_eq_q (by decide) (by decide) (by decide)

end Cslib.Crypto.PublicKey.RSA.CRTFaultAttackTests
