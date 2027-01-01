/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.SymmetricKey.BlockCipherUniformFamily

/-!
# A block cipher with super-polynomial block space is a PRP iff it is a PRF

`Cslib.Crypto.BlockCipher.prpSecure_iff_prfSecure` states that, for a uniform block cipher whose
block length `b n` makes `2^{-b n}` negligible, PRP security against efficient randomized adaptive
forward-query distinguishers (`PPTForward`, for every polynomial bound on the coins) is equivalent
to PRF security of the same keyed permutations against the same distinguishers; and that, for
every parameter `n`, every finite nonempty coin set and every distinguisher with uniform coins
from that set making at most `q` queries, the PRP and PRF advantages differ by at most
`binom(q, 2) / 2^{b n}`.
-/

@[expose] public section

namespace Cslib.Crypto.BlockCipher

open Cslib.Crypto.Framework

/-- **A block cipher with super-polynomial block space is a PRP iff it is a PRF.** Let
$E = F$ be a uniform block cipher with key length $\kappa(n)$ and block length $b(n)$, so that each
key acts as a permutation of the $2^{b(n)}$ blocks of $b(n)$ bits, and suppose that $2^{-b(n)}$ is
negligible. Then the following hold.

* $F$ is a pseudorandom permutation if and only if it is a pseudorandom function, viewed as a keyed
  function from $b(n)$-bit blocks to $b(n)$-bit blocks: for every polynomial bound on the coins,
  every family of efficient randomized adaptive forward-query distinguishers (`PPTForward`) has
  negligible PRP advantage against $F$ exactly when, for every polynomial bound on the coins,
  every such family has negligible PRF advantage against $F$.
* For every parameter $n$, every finite nonempty coin set and every distinguisher with uniform
  coins making at most $q$ oracle queries, its PRP advantage against $F(n, \cdot)$ and its PRF
  advantage against $F(n, \cdot)$ differ by at most $\binom{q}{2} / 2^{b(n)}$.

The hypothesis `_hF` (that $F$ is a uniform block cipher, with efficient lengths, encryption and
decryption) is kept from the result as stated; neither conclusion needs it.

Source: M. Bellare and P. Rogaway, *The Security of Triple Encryption and a Framework for
Code-Based Game-Playing Proofs*, EUROCRYPT 2006, LNCS 4004, pp. 409–426, the PRP/PRF switching
lemma (not read; unverified); M. Bellare, J. Kilian and P. Rogaway, *The Security of the Cipher
Block Chaining Message Authentication Code*, Journal of Computer and System Sciences 61(3) (2000),
Proposition 2.5 (not read; unverified). -/
public theorem_wanted prpSecure_iff_prfSecure (κ b : ℕ → ℕ) (F : CipherFamily κ b)
    (_hF : IsUniformBlockCipher κ b F) (hb : NegligibleAdv fun n => ((2 : ℝ) ^ b n)⁻¹) :
    ((∀ coins : Polynomial ℕ,
        Cslib.Crypto.PRP.PRPSecure (S := fun n => Fin (coins.eval n) → Bool) F
          (PPTForward b coins)) ↔
      ∀ coins : Polynomial ℕ,
        Cslib.Crypto.PRF.PRFSecure (S := fun n => Fin (coins.eval n) → Bool)
          (fun n k => ⇑(F n k)) (PPTForward b coins)) ∧
    ∀ (n q : ℕ) (S : Type) [Fintype S] [Nonempty S]
      (D : S → Cslib.Crypto.PRF.OracleComp (Fin (b n) → Bool) (Fin (b n) → Bool) Bool),
      (∀ s, FreeM.IsQueryBounded q (D s)) →
      |Cslib.Crypto.PRP.prpAdvantage (F n) D -
          Cslib.Crypto.PRF.prfAdvantage (fun k => ⇑(F n k)) D| ≤ (q.choose 2 : ℝ) / 2 ^ b n

end Cslib.Crypto.BlockCipher
