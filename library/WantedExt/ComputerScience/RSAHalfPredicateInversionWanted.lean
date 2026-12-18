/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.PublicKey.RSA.HalfPredicate
public import MathlibExt.Computability.BinaryNatEncoding

/-!
# Polynomial-time recovery and RSA inversion from half-predicate answers
-/

namespace Cslib.Crypto.PublicKey.RSA

open Cslib.Crypto.Framework Cslib.Crypto.PublicKey.Assumptions

/-- **Polynomial-time recovery and RSA inversion from the half predicate.**
For odd `N ≤ 2 ^ m`, the bits `halfBit N x (2 ^ k)` for `k < m` determine every
`x < N`. The existing `halfDecode` recovers `x` in polynomial time from the finite
input `(N, bits)`, using the canonical binary natural-number and list encodings;
the input length is proportional to `N.size + bits.length`. Its value is
`(c * N + 2 ^ m - 1) / 2 ^ m`, where `c = halfDigits m (fun k => bits.getD k false)`.
Oddness is necessary: for positive even `N`, `N / 2` and zero have identical answers.

For an RSA key with odd modulus, a perfect half-predicate oracle on encrypted
canonical representatives yields inversion by querying `2 ^ (k * e) * y` for
`k < m`. Half and least-significant-bit oracles convert to each other with one
query. The corresponding adversaries win `rsaGame` with probability one when
all keys in the distribution's support have odd moduli. The polynomial-time
clause concerns finite-input decoding; oracle correctness is required on every
plaintext, with no noisy-predictor assumption.

Sources: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
version 0.6, 2023, Exercise 12.21; W. Alexi, B. Chor, O. Goldreich and C.-P. Schnorr,
*RSA and Rabin Functions: Certain Parts Are as Hard as the Whole*, SIAM Journal
on Computing 17(2) (1988), 194–209, Theorem 1 and its Section 5 corollary. -/
public theorem_wanted halfBit_oracle_inverts_rsa_polyTime :
    MetaMathlibExt.ComplexityTheory.IsPolyTime
      (fun input : ℕ × List Bool =>
        halfDecode input.1 input.2.length (fun k => input.2.getD k false)) ∧
    (∀ (N m x : ℕ) (bits : List Bool), Odd N → N ≤ 2 ^ m → x < N →
      bits.length = m → (∀ k < m, bits.getD k false = halfBit N x (2 ^ k)) →
      halfDecode N bits.length (fun k => bits.getD k false) = x ∧
        ∀ x' < N, (∀ k < m, halfBit N x' (2 ^ k) = halfBit N x (2 ^ k)) → x' = x) ∧
    (∀ N : ℕ, Even N → 0 < N →
      0 < N / 2 ∧ N / 2 < N ∧ ∀ r, halfBit N (N / 2) r = halfBit N 0 r) ∧
    (∀ (key : Key) (m : ℕ) (O : ZMod key.n → Bool), Odd key.n → key.n ≤ 2 ^ m →
      (∀ w : ZMod key.n, O (key.encrypt w) = decide (key.n < 2 * w.val)) →
      ∀ x : ZMod key.n,
        (∀ k, (2 : ZMod key.n) ^ (k * key.e) * key.encrypt x = key.encrypt (2 ^ k * x)) ∧
          halfInvert key.publicKey m O (key.encrypt x) = x) ∧
    (∀ (key : Key) (O : ZMod key.n → Bool), Odd key.n →
      ((∀ w : ZMod key.n, O (key.encrypt w) = decide (w.val % 2 = 1)) →
        ∀ w : ZMod key.n, O (2 ^ key.e * key.encrypt w) = decide (key.n < 2 * w.val)) ∧
      ((∀ w : ZMod key.n, O (key.encrypt w) = decide (key.n < 2 * w.val)) →
        ∀ w : ZMod key.n, O (2⁻¹ ^ key.e * key.encrypt w) = decide (w.val % 2 = 1))) ∧
    (∀ (S : Type) [Fintype S] [Nonempty S] (gen : PMF Key)
      (O : (pk : PubKey) → ZMod pk.n → Bool), (∀ key ∈ gen.support, Odd key.n) →
      ((∀ key ∈ gen.support, ∀ w : ZMod key.n,
          O key.publicKey (key.encrypt w) = decide (key.n < 2 * w.val)) →
        winProb (rsaGame gen (halfAdversary (S := S) O)) = 1) ∧
      ((∀ key ∈ gen.support, ∀ w : ZMod key.n,
          O key.publicKey (key.encrypt w) = decide (w.val % 2 = 1)) →
        winProb (rsaGame gen (lsbAdversary (S := S) O)) = 1))

end Cslib.Crypto.PublicKey.RSA
