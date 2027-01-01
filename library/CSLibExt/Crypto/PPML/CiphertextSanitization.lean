/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Asymptotic
public import CSLibExt.Crypto.Framework.Games
public import MathlibExt.Probability.TotalVariationDistance

/-!
# Ciphertext sanitization

A sanitization algorithm for a public-key encryption scheme is a public randomized map on
ciphertexts which, for all but a small fraction of generated key pairs, keeps the message of every
ciphertext that decrypts to one, and sends any two ciphertexts with the same message to nearly the
same distribution, even for an observer who holds the secret key. Applied to the outputs of
homomorphic evaluations, it hides how they were computed (Ducas and Stehlé): for those key pairs,
two evaluated ciphertexts that decrypt to the same message have statistically close sanitized
outputs, while ciphertexts that decrypt to no message are unconstrained.

`IsSanitizer S sanitize` states this for a family `S n` of public-key schemes, indexed by the
security parameter `n`, and a family `sanitize n pk` of randomized maps on ciphertexts:
* *message-preserving*: for a negligible `ν`, with probability at least `1 - ν n` over the key
  pair, every ciphertext that decrypts to a message is sent only to ciphertexts that decrypt to the
  same message;
* *statistically sanitizing*: with probability at least `1 - 2⁻ⁿ` over the key pair, any two
  ciphertexts that decrypt to the same message are sent to distributions at total variation
  distance at most `2⁻ⁿ`.

## Implementation notes

* Decryption may reject (`none`). Both conditions concern only ciphertexts that decrypt to a
  message, and nothing is required of rejected ones. Ducas and Stehlé assume that every ciphertext
  decrypts to a message (their §2.1).
* The two output distributions are compared under the discrete σ-algebra, for which the total
  variation distance of two probability mass functions is their statistical distance (Ducas and
  Stehlé, §2.2).
* The sanitizing bound is the concrete `2⁻ⁿ`, at each security parameter `n` for each fixed key
  pair in the statistically sanitizing condition's event of probability at least `1 - 2⁻ⁿ`, not an
  asymptotic indistinguishability of ensembles; key pairs outside that event are unconstrained.
* Running time is not modeled.

## References

* [L. Ducas and D. Stehlé, *Sanitization of FHE Ciphertexts* (§2.1, §2.2 and
  Definition 3.1)][ducas2016sanitization]
-/

@[expose] public section

namespace Cslib.Crypto.PPML.CiphertextSanitization

open Cslib.Crypto.Framework MathlibExt.Probability.TotalVariationDistance

variable {M PK SK C : ℕ → Type*}

/-- **Ciphertext sanitization.** For each security parameter $n \in \mathbb N$, let $S_n$ be a
public-key encryption scheme with sets of messages, public keys, secret keys and ciphertexts that
may depend on $n$: a key generation $\mathrm{Gen}_n$, which is a probability distribution on key
pairs $(pk,sk)$; a randomized encryption, which sends a public key and a message to a probability
distribution on ciphertexts; and a decryption $\mathrm{Dec}_n(sk,c)$, which returns a message or
rejects the ciphertext $c$. For each public key $pk$ and each ciphertext $c$, let
$\mathrm{San}_n(pk,c)$ be a probability distribution on ciphertexts. Then $\mathrm{San}$ is a
*sanitization algorithm* for $S$ when it is

* *message-preserving*: there is a function $\nu : \mathbb N \to \mathbb R$ such that, for every
  natural number $k$, $\nu(n) \le n^{-k}$ for all large $n$, and such that, for every $n$, with
  probability at least $1-\nu(n)$ over the key pair $(pk,sk)$ drawn from $\mathrm{Gen}_n$, every
  ciphertext $c$ with $\mathrm{Dec}_n(sk,c) = m$ for a message $m$ is sent by
  $\mathrm{San}_n(pk,\cdot)$ only to ciphertexts $c'$ with $\mathrm{Dec}_n(sk,c') = m$; and
* *statistically sanitizing*: for every $n$, with probability at least $1-2^{-n}$ over the key
  pair $(pk,sk)$ drawn from $\mathrm{Gen}_n$, any two ciphertexts $c$ and $c'$ that decrypt under
  $sk$ to the same message have $\mathrm{San}_n(pk,c)$ and $\mathrm{San}_n(pk,c')$ at total
  variation distance at most $2^{-n}$, for that fixed key pair.

The total variation distance of two distributions $P$ and $Q$ on ciphertexts is
$\sup_B |P(B) - Q(B)|$ over all sets $B$ of ciphertexts, their statistical distance. The bound
$2^{-n}$ is concrete, for each $n$ and each fixed key pair in the statistically sanitizing
condition's event of probability at least $1-2^{-n}$; it is not an asymptotic
indistinguishability, and key pairs outside that event are unconstrained. Ciphertexts that decrypt
to no message are unconstrained.

Source: [L. Ducas and D. Stehlé, *Sanitization of FHE Ciphertexts* (§3,
Definition 3.1)][ducas2016sanitization], stated there for polynomial-time sanitizers and for
schemes in which every ciphertext decrypts to a message. -/
def IsSanitizer (S : (n : ℕ) → PKEScheme (M n) (PK n) (SK n) (C n))
    (sanitize : (n : ℕ) → PK n → C n → PMF (C n)) : Prop :=
  (∃ ν : ℕ → ℝ, NegligibleAdv ν ∧ ∀ n, 1 - ν n ≤ ((S n).gen.toOuterMeasure
      {kp | ∀ c m, (S n).dec kp.2 c = some m →
        ∀ c' ∈ (sanitize n kp.1 c).support, (S n).dec kp.2 c' = some m}).toReal) ∧
  ∀ n, 1 - 1 / 2 ^ n ≤ ((S n).gen.toOuterMeasure
      {kp | ∀ c c' m, (S n).dec kp.2 c = some m → (S n).dec kp.2 c' = some m →
        letI : MeasurableSpace (C n) := ⊤
        totalVariationDist (sanitize n kp.1 c).toMeasure (sanitize n kp.1 c').toMeasure ≤
          1 / 2 ^ n}).toReal

end Cslib.Crypto.PPML.CiphertextSanitization
