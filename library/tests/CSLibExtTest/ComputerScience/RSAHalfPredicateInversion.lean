/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.RSAHalfPredicateInversion
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for polynomial-time RSA half-predicate inversion

The six answers for 5 modulo 33 give a 31-bit framed input. The RSA examples use
the same modulus, including challenges that are nonunits.
-/

namespace Cslib.Crypto.PublicKey.RSA

open Cslib.Crypto.Framework Cslib.Crypto.PublicKey.Assumptions
open MetaMathlibExt.BitstringEncoding

private def answers : List Bool := [false, false, true, false, false, true]

example : ∃ M : Turing.TM2ComputableInPolyTime bitEncode bitEncode
    (fun p : ℕ × List Bool => halfDecode p.1 p.2.length (fun k => p.2.getD k false)),
    (M.outputsFun (33, answers)).steps ≤ M.time.eval 31 := by
  obtain ⟨M⟩ := halfBit_oracle_inverts_rsa_polyTime.1
  exact ⟨M, (M.outputsFun (33, answers)).steps_le_m⟩

example : halfDecode 33 answers.length (fun k => answers.getD k false) = 5 ∧
    ∀ x < 33, (∀ k < 6, halfBit 33 x (2 ^ k) = halfBit 33 5 (2 ^ k)) → x = 5 :=
  halfBit_oracle_inverts_rsa_polyTime.2.1 33 6 5 answers ⟨16, rfl⟩
    (by decide) (by decide) rfl (by decide)

example : 0 < (16 : ℕ) ∧ 16 < (32 : ℕ) ∧ ∀ r, halfBit 32 16 r = halfBit 32 0 r :=
  halfBit_oracle_inverts_rsa_polyTime.2.2.1 32 ⟨16, rfl⟩ (by decide)

private def key : Key where
  p := 3
  q := 11
  hp := by norm_num
  hq := by norm_num
  hpq := by decide
  e := 3
  d := 7
  hed_p := by decide
  hed_q := by decide

private theorem odd_modulus : Odd key.n := ⟨16, rfl⟩

private def upper (pk : PubKey) (y : ZMod pk.n) := decide (pk.n < 2 * (y ^ key.d).val)

private def parity (pk : PubKey) (y : ZMod pk.n) := decide ((y ^ key.d).val % 2 = 1)

private theorem upper_correct (w : ZMod key.n) :
    upper key.publicKey (key.encrypt w) = decide (key.n < 2 * w.val) := by
  change decide (key.n < 2 * (key.decrypt (key.encrypt w)).val) = _
  rw [Key.decrypt_encrypt]

private theorem parity_correct (w : ZMod key.n) :
    parity key.publicKey (key.encrypt w) = decide (w.val % 2 = 1) := by
  change decide ((key.decrypt (key.encrypt w)).val % 2 = 1) = _
  rw [Key.decrypt_encrypt]

example (x : ZMod key.n) :
    (∀ k, (2 : ZMod key.n) ^ (k * key.e) * key.encrypt x = key.encrypt (2 ^ k * x)) ∧
      halfInvert key.publicKey 6 (upper key.publicKey) (key.encrypt x) = x :=
  halfBit_oracle_inverts_rsa_polyTime.2.2.2.1 key 6 _ odd_modulus (by decide) upper_correct x

example (x : ZMod key.n) :
    parity key.publicKey (show ZMod key.n from 2 ^ key.e * key.encrypt x) =
      decide (key.n < 2 * x.val) ∧
    upper key.publicKey (show ZMod key.n from 2⁻¹ ^ key.e * key.encrypt x) =
      decide (x.val % 2 = 1) := by
  have convert := halfBit_oracle_inverts_rsa_polyTime.2.2.2.2.1 key
  exact ⟨(convert (parity key.publicKey) odd_modulus).1 parity_correct x,
    (convert (upper key.publicKey) odd_modulus).2 upper_correct x⟩

example :
    winProb (rsaGame (PMF.pure key) (halfAdversary (S := Bool) upper)) = 1 ∧
    winProb (rsaGame (PMF.pure key) (lsbAdversary (S := Bool) parity)) = 1 := by
  have games := halfBit_oracle_inverts_rsa_polyTime.2.2.2.2.2 Bool (PMF.pure key)
  have ho : ∀ k ∈ (PMF.pure key).support, Odd k.n := by simpa using odd_modulus
  constructor
  · apply (games upper ho).1
    simpa using upper_correct
  · apply (games parity ho).2
    simpa using parity_correct

end Cslib.Crypto.PublicKey.RSA
