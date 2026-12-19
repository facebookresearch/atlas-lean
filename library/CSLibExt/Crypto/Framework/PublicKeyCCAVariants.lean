/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Asymptotic
public import MathlibExt.Computability.Complexity

/-!
# Single-challenge, non-adaptive and multi-challenge CCA security

Chosen-ciphertext security of public-key encryption with bitstring messages, keys and
ciphertexts, in three variants: the single-challenge notion (1CCA), its non-adaptive form, in
which every decryption query comes before the challenge, and the multi-challenge notion, with
polynomially many challenge pairs under one common bit. The adversary is a pair of
polynomial-time functions of its view (security parameter, public key, random tape and oracle
transcript): one chooses the next query, the other the final guess.

The fixed-length single-challenge predicate `pubCCA1Secure` is a separate definition and is not
used here.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6
(January 2023), Section 12.1: Attack Game 12.1 and Definitions 12.1 and 12.2 (pp. 467–468) and
their bit-guessing version (p. 469); Section 12.11: Exercise 12.28 (p. 522).
-/

@[expose] public section

namespace Cslib.Crypto.Framework

open MetaMathlibExt MetaMathlibExt.ComplexityTheory

/-- **Variants of public-key chosen-ciphertext security.** `single` allows one challenge pair
and decryption queries before and after it; `nonAdaptive` allows one challenge pair and
decryption queries only before it; `multiChallenge` allows any number of challenge pairs, with
decryption queries before, between and after them.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6
(January 2023): Definition 12.2 (p. 468) for `single`, Exercise 12.28 (p. 522) for
`nonAdaptive`, and Attack Game 12.1 with Definition 12.1 (pp. 467–468) for `multiChallenge`. -/
inductive PubCCAVariant where
  /-- One challenge pair, with decryption queries before and after it. -/
  | single
  /-- One challenge pair, with every decryption query before it. -/
  | nonAdaptive
  /-- Any number of challenge pairs, interleaved with decryption queries. -/
  | multiChallenge
  deriving DecidableEq

/-- **View of a chosen-ciphertext adversary.** The unary security parameter, the public key,
the random tape and the oracle transcript. A transcript entry `(isChallenge, x, y, answer)`
records the challenge pair `(x, y)` with its ciphertext `answer` when `isChallenge` is true, and
the decryption query `x` with its answer when it is false, `y` then being empty. A decryption
answer is `[false]` for `⊥` and `true :: m` for the message `m`.

Source: introduced here. -/
abbrev PubCCAView :=
  List Bool × List Bool × List Bool × List (Bool × List Bool × List Bool × List Bool)

/-- **Challenge ciphertexts of a view.** The ciphertexts returned so far for challenge pairs,
in order.

Source: introduced here. -/
def PubCCAView.challenges (view : PubCCAView) : List (List Bool) :=
  (view.2.2.2.filter fun e => e.1).map fun e => e.2.2.2

/-- **Oracle rounds of the chosen-ciphertext experiment.** At most `fuel` queries, against the
scheme `S` with key pair `(pk, sk)` and challenge bit `b`. The query function `next` returns
`(continue, isChallenge, x, y)` from the current view.
- If `continue` is false, the rounds stop.
- A challenge pair `(x, y)` is answered with an encryption under `pk` of `y` when `b` is true
  and of `x` when `b` is false, and recorded with its ciphertext. It is admitted when `x` and `y`
  have the same length, at most `cap`, and, except for `multiChallenge`, no challenge was made
  before.
- A decryption query `x` of length at most `cap` is answered with `[false]` if `x` is one of the
  challenge ciphertexts returned so far, and otherwise with the encoded decryption of `x` under
  `sk`. For `nonAdaptive` it is admitted only before the challenge.
- A query that is not admitted stops the rounds.

Each answered query is appended to the transcript with its answer, and the result is the
distribution of the final view.

Source: the queries of Attack Game 12.1 of D. Boneh and V. Shoup, *A Graduate Course in Applied
Cryptography*, version 0.6 (January 2023), pp. 467–468, restricted as in Definition 12.2 (p. 468)
and Exercise 12.28 (p. 522); the fuel, the length cap, the stopping rules and the `⊥` answer to a
challenge ciphertext are introduced here. -/
noncomputable def pubCCAVariantRounds (v : PubCCAVariant)
    (S : PKEScheme (List Bool) (List Bool) (List Bool) (List Bool)) (pk sk : List Bool)
    (b : Bool) (cap : ℕ) (next : PubCCAView → Bool × Bool × List Bool × List Bool) :
    ℕ → PubCCAView → PMF PubCCAView
  | 0, view => PMF.pure view
  | fuel + 1, view =>
      match next view with
      | (false, _, _, _) => PMF.pure view
      | (true, true, x, y) =>
          if (v = .multiChallenge ∨ view.challenges = []) ∧ x.length = y.length ∧
              x.length ≤ cap then
            (S.enc pk (pick (x, y) b)).bind fun c =>
              pubCCAVariantRounds v S pk sk b cap next fuel
                (view.1, view.2.1, view.2.2.1, view.2.2.2 ++ [(true, x, y, c)])
          else PMF.pure view
      | (true, false, x, _) =>
          if (v ≠ .nonAdaptive ∨ view.challenges = []) ∧ x.length ≤ cap then
            let answer : List Bool :=
              if x ∈ view.challenges then [false]
              else match S.dec sk x with
                | none => [false]
                | some m => true :: m
            pubCCAVariantRounds v S pk sk b cap next fuel
              (view.1, view.2.1, view.2.2.1, view.2.2.2 ++ [(false, x, [], answer)])
          else PMF.pure view

/-- **Chosen-ciphertext experiment with challenge bit `b`.** Generate a key pair with `S.gen`
and a uniform random tape of `budget` bits, run at most `budget` oracle rounds with query
length cap `budget`, starting from the view with unary security parameter `n`, the public key,
the tape and the empty transcript, and output `guess` of the final view. The rounds are those
of the variant `v`.

Source: Experiment `b` of Attack Game 12.1 of D. Boneh and V. Shoup, *A Graduate Course in
Applied Cryptography*, version 0.6 (January 2023), pp. 467–468; the random tape, the budget and
the starting view are introduced here. -/
noncomputable def pubCCAVariantExp (v : PubCCAVariant)
    (S : PKEScheme (List Bool) (List Bool) (List Bool) (List Bool)) (budget n : ℕ)
    (next : PubCCAView → Bool × Bool × List Bool × List Bool) (guess : PubCCAView → Bool)
    (b : Bool) : PMF Bool :=
  S.gen.bind fun kp =>
    (Cslib.Probability.PMF.uniformOfFintype (Fin budget → Bool)).bind fun coins =>
      (pubCCAVariantRounds v S kp.1 kp.2 b budget next budget
        (List.replicate n true, kp.1, List.ofFn coins, [])).map guess

/-- **Single-challenge, non-adaptive and multi-challenge chosen-ciphertext security of
public-key encryption.** For a family of public-key schemes `Sch n` on bitstrings, the
predicate: every efficient adversary has negligible advantage `|Pr[b̂ = b] - 1/2|` in the
bit-guessing game, where a uniform bit `b` is drawn and the experiment `pubCCAVariantExp` with
bit `b` is run.

In the experiment the adversary receives the public key and queries a challenger.
- A challenge query is a pair `(m₀, m₁)` of messages of the same length; the challenger returns
  an encryption of `m_b` under the public key.
- A decryption query is a ciphertext; the challenger returns its decryption under the secret
  key, or `⊥` when it is a ciphertext already returned for a challenge query. So a challenge
  ciphertext is never decrypted once it has been returned.
- At the end the adversary outputs a guess `b̂` for the bit.

The variant `v` restricts the queries.
- `single` (1CCA): at most one challenge query, with decryption queries before and after it.
- `nonAdaptive`: at most one challenge query, with every decryption query before it.
- `multiChallenge`: polynomially many challenge queries under the common bit `b`,
  with decryption queries before, between and after them.

For `single` and `nonAdaptive` the interaction may end before any challenge query is made.

An efficient adversary is a polynomial `budget` and two polynomial-time functions of the view
(`IsPolyTime`), `next` choosing the next query and `guess` the final bit. At parameter `n` it has
`budget n` uniform random bits and makes at most `budget n` queries, each of length at most
`budget n`. A query outside its variant's rules, or a challenge pair of unequal lengths, ends the
interaction, after which the adversary can only guess. Correctness and efficiency of the scheme
itself are separate properties.

Sources:
- [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography* (version 0.6, January
  2023: Section 12.1, Attack Game 12.1 and Definition 12.1, pp. 467–468, for the
  multi-challenge notion and Definition 12.2, p. 468, for 1CCA, in the bit-guessing version of
  (12.1) and (12.2), p. 469, whose advantage is half that of those definitions; and
  Section 12.11, Exercise 12.28, p. 522, for the non-adaptive notion)][boneh2023graduate]. There
  the adversary may not submit a challenge ciphertext for decryption; here such a query is
  answered with `⊥`.
- For 1CCA: [J. Katz and Y. Lindell, *Introduction to Modern Cryptography* (third edition, CRC
  Press, 2020, Chapter 12, chosen-ciphertext security of public-key
  encryption)][katz2020modern] (not read; unverified). -/
def pubCCAVariantSecure (v : PubCCAVariant)
    (Sch : (n : ℕ) → PKEScheme (List Bool) (List Bool) (List Bool) (List Bool)) : Prop :=
  ∀ (budget : Polynomial ℕ) (next : PubCCAView → Bool × Bool × List Bool × List Bool)
    (guess : PubCCAView → Bool), IsPolyTime next → IsPolyTime guess →
    NegligibleAdv fun n =>
      guessAdvantage (bitGame (pubCCAVariantExp v (Sch n) (budget.eval n) n next guess))

end Cslib.Crypto.Framework

end
