/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PublicKey.RSA.SharedPrimePolyTime
public import CSLibExtTest.Crypto.PublicKey.RSA.SharedPrimeTests
public import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for the polynomial-time gcd of RSA moduli that share a prime

* The input code of the moduli `(15, 21)` of the keys with primes `3, 5` and `3, 7` is the four
  bits of `15` tagged with `Sum.inl`, then the five bits of `21` tagged with `Sum.inr`, least
  significant bit first, and the output code of their gcd `3` is `[true, true]`. A machine given by
  `Key.gcd_n_eq_of_shared_prime_polyTime` turns the first into the second within its time bound at
  the input length `9`, and the theorem's second part divides the moduli by the gcd into `5`
  and `7`.
* On the moduli `3233 = 61 * 53` and `3599 = 61 * 59`, whose codes have `12` bits each, such a
  machine outputs the code of `61` within its time bound at the input length `24`.
* Zero components: the code of `(0, 6)` holds only the bits of `6`, and the output is the code of
  `6`; the code of `(0, 0)` is empty, and so is the output, the code of `0`.
-/

@[expose] public section

namespace Cslib.Crypto.PublicKey.RSA.SharedPrimePolyTimeTests

open Cslib.Crypto.PublicKey Cslib.Crypto.PublicKey.RSA.SharedPrimeTests Computability Turing

/-- The polynomial-time gcd computations of the theorem's first part. -/
abbrev GcdInPolyTime : Type 1 :=
  TM2ComputableInPolyTime (encodingProd encodingNatBool encodingNatBool).encode
    encodingNatBool.encode (fun x : ℕ × ℕ => Nat.gcd x.1 x.2)

/-- The input code of `(15, 21)`: the bits of `15`, then those of `21`, least significant bit
first, tagged with the side they come from. -/
example : (encodingProd encodingNatBool encodingNatBool).encode (15, 21) =
    [.inl true, .inl true, .inl true, .inl true,
      .inr true, .inr false, .inr true, .inr false, .inr true] := by
  decide

/-- The output code of `3` is `[true, true]`. -/
example : encodingNatBool.encode 3 = [true, true] := by decide

/-- A machine of the theorem's first part turns the code of the moduli `(15, 21)` into the code of
their gcd `3` within its time bound at the input length `9`. -/
example : ∃ h : GcdInPolyTime, Nonempty (TM2OutputsInTime h.tm
    (List.map h.inputAlphabet.invFun ([.inl true, .inl true, .inl true, .inl true,
      .inr true, .inr false, .inr true, .inr false, .inr true] : List (Bool ⊕ Bool)))
    (some (List.map h.outputAlphabet.invFun [true, true])) (h.time.eval 9)) := by
  obtain ⟨h⟩ := RSA.Key.gcd_n_eq_of_shared_prime_polyTime.1
  exact ⟨h, ⟨h.outputsFun (15, 21)⟩⟩

/-- The theorem's second part on the keys with primes `3, 5` and `3, 7`: the gcd `3` of their
moduli divides them into `5` and `7`. -/
example : Nat.gcd key35.n key37.n = 3 ∧ key35.n / Nat.gcd key35.n key37.n = 5 ∧
    key37.n / Nat.gcd key35.n key37.n = 7 :=
  RSA.Key.gcd_n_eq_of_shared_prime_polyTime.2 key35 key37 3 5 7 (by norm_num) (by norm_num)
    (by norm_num) rfl rfl (by decide)

/-- On the moduli `3233 = 61 * 53` and `3599 = 61 * 59`, a machine of the theorem's first part
outputs the code of their gcd `61` within its time bound at the input length `24`, and the
theorem's second part divides the moduli by it into `53` and `59`. -/
example : (∃ h : GcdInPolyTime, Nonempty (TM2OutputsInTime h.tm
      (List.map h.inputAlphabet.invFun
        ((encodingProd encodingNatBool encodingNatBool).encode (key6153.n, key6159.n)))
      (some (List.map h.outputAlphabet.invFun (encodingNatBool.encode 61))) (h.time.eval 24))) ∧
    key6153.n / 61 = 53 ∧ key6159.n / 61 = 59 := by
  obtain ⟨hg, h₁, h₂⟩ := RSA.Key.gcd_n_eq_of_shared_prime_polyTime.2 key6153 key6159 61 53 59
    (by norm_num) (by norm_num) (by norm_num) rfl rfl (by decide)
  obtain ⟨h⟩ := RSA.Key.gcd_n_eq_of_shared_prime_polyTime.1
  have hlen :
      ((encodingProd encodingNatBool encodingNatBool).encode (key6153.n, key6159.n)).length =
        24 := by
    decide
  rw [hg] at h₁ h₂
  refine ⟨⟨h, ?_⟩, h₁, h₂⟩
  rw [← hlen, ← hg]
  exact ⟨h.outputsFun (key6153.n, key6159.n)⟩

/-- A zero first component contributes no symbol: on the code of `(0, 6)`, the bits of `6`, the
output is the code of `6 = Nat.gcd 0 6`. -/
example : ∃ h : GcdInPolyTime, Nonempty (TM2OutputsInTime h.tm
    (List.map h.inputAlphabet.invFun ([.inr false, .inr true, .inr true] : List (Bool ⊕ Bool)))
    (some (List.map h.outputAlphabet.invFun [false, true, true])) (h.time.eval 3)) := by
  obtain ⟨h⟩ := RSA.Key.gcd_n_eq_of_shared_prime_polyTime.1
  exact ⟨h, ⟨h.outputsFun (0, 6)⟩⟩

/-- The code of `(0, 0)` is empty, and so is the output, the code of `0 = Nat.gcd 0 0`. -/
example : ∃ h : GcdInPolyTime, Nonempty (TM2OutputsInTime h.tm [] (some []) (h.time.eval 0)) := by
  obtain ⟨h⟩ := RSA.Key.gcd_n_eq_of_shared_prime_polyTime.1
  exact ⟨h, ⟨h.outputsFun (0, 0)⟩⟩

end Cslib.Crypto.PublicKey.RSA.SharedPrimePolyTimeTests
