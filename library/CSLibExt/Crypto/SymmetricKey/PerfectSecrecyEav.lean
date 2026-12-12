/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.CpaPureStages

/-!
# Perfect secrecy gives zero one-time semantic-security advantage

When a symmetric cipher has the same ciphertext law for every message, every zero-query
adversary that selects admissible challenge pairs has zero guessing advantage, for any
admissibility relation. Key generation, encryption, and the adversary's coins are modeled by
arbitrary, possibly nonuniform, probability mass functions. The carrier types need not be finite.
For a length-revealing one-time pad, the more general
`cpaAdvantage_eq_zero_of_equal_admissible_ciphertext_laws_of_queryBounded_zero` instead applies
to equal-length pairs.

## References

* Dan Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (2023),
  Definition 2.1 and Theorem 2.1 (ciphertext laws), §2.2.2, Attack Game 2.1 (one-time semantic
  security), and Examples 2.1, 2.2 and 2.5 and Theorem 2.2 (one-time pads).
  <https://toc.cryptobook.us/book.pdf>
* C. E. Shannon, *Communication Theory of Secrecy Systems*, Bell System Technical Journal
  28(4), 656–715 (1949), §10, Theorem 6 (perfect secrecy).
-/

public section

namespace Cslib.Crypto.Framework

/-- **Perfect secrecy implies zero one-time semantic-security advantage.** Suppose the
ciphertext laws of all pairs of messages coincide, averaging over key generation and any
randomness in encryption. For any predicate `Admissible`, an adversary that selects an
`Admissible` challenge pair at each supported coin value and makes zero encryption queries
across both stages has guessing advantage `|Pr[correct guess] - 1/2| = 0`. Key generation,
encryption, and the adversary's coins are modeled by arbitrary, possibly nonuniform, probability
mass functions. The carrier types need not be finite. There is no restriction on the adversary's
computation or on decryption.

This combines the ciphertext-law characterization of perfect secrecy (Shannon, §10, Theorem 6;
Boneh and Shoup, Theorem 2.1) with the one-time game (Boneh and Shoup, §2.2.2, Attack Game 2.1).
The guessing normalization is half the absolute difference in the two probabilities of guessing
`1`. -/
theorem cpaAdvantage_eq_zero_of_perfect_secrecy_of_queryBounded_zero {M K C R : Type*}
    (S : SymmEncScheme M K C) (A : CPAAdversary M C R) (Admissible : M → M → Prop)
    (hA : A.QueryBounded 0)
    (hPairs : ∀ r ∈ A.coins.support, ∀ out,
      A.run r = OracleComp.done out → Admissible out.1.1 out.1.2)
    (hLaw : ∀ m₀ m₁, (S.gen.bind fun k => S.enc k m₀) = (S.gen.bind fun k => S.enc k m₁)) :
    cpaAdvantage S A = 0 :=
  cpaAdvantage_eq_zero_of_equal_admissible_ciphertext_laws_of_queryBounded_zero
    S A Admissible hA hPairs (fun m₀ m₁ _ => hLaw m₀ m₁)

end Cslib.Crypto.Framework
