/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.SymmetricKey.BlockCipherUniformFamily
public import CSLibExt.Crypto.SymmetricKey.PRF
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The birthday distinguisher against a block cipher viewed as a PRF (statement)

A distinguisher that queries $Q$ distinct blocks and outputs $1$ exactly when two answers coincide
never outputs $1$ against a block cipher, while against a random function it outputs $1$ with
the birthday collision probability. Consequently a block cipher whose block length is at least $1$
for all large $n$ and whose block space is not super-polynomial is not a PRF.
-/

public section

namespace WantedExt.ComputerScience.BirthdayDistinguisherWanted

open Cslib.Crypto.PRF Cslib.Crypto.BlockCipher

/-- **The birthday distinguisher against a block cipher viewed as a PRF.** Let $E$ be a block cipher
with block length $b \ge 1$: a permutation $E_k$ of the $b$-bit blocks for each key $k$ in a finite
nonempty set $K$, so that the block set has $N = 2^b$ elements. Let the distinguisher $D$ query
$Q \le N$ distinct blocks $\iota(0), \dots, \iota(Q - 1)$ and output $1$ if and only if two answers
coincide. Against $E$ it never outputs $1$ (`prfReal`), and its advantage (`prfAdvantage`) is
exactly $1 - N (N - 1) \cdots (N - Q + 1) / N^Q$, which is at least
$1 - e^{-Q (Q - 1) / 2N}$, and at least $0.316 \cdot Q (Q - 1) / N \ge Q (Q - 1) / (4 N)$ when
$1 \le Q \le \sqrt{2 N}$.

Consequently a block cipher (uniform family) $F$ with block lengths $b(n)$, that is, a family with
`(uniformBlockCipher κ b).1.1 F`, whose block space $N = 2^{b(n)}$ is not super-polynomial, with
$b(n) \ge 1$ for all large $n$ and $N \le p(n)$ for a polynomial $p$ and infinitely many $n$, is
not a PRF.

The distinguisher uses no coins (`Unit`) and asks its queries in the order of $\iota$; this encoding
is introduced here. Reading "is a PRF" for a uniform block cipher as `PRFSecure` against the
efficient forward-query distinguishers `PPTForward b coins` for every polynomial coin bound, the
PRF analogue of the PRP refinement in `uniformBlockCipher`, is introduced here; "not a PRF" is its
negation.

Source: as stated on the repository page `birthday-distinguisher-against-block-ciphers.md` in
`graph/roadmap/ComputerScience/cryptography/symmetric-key/block-ciphers-and-strong-prps/`, which
credits M. Bellare, J. Kilian and P. Rogaway, *The Security of the Cipher Block Chaining Message
Authentication Code*, Journal of Computer and System Sciences 61(3), 2000, pp. 362–399,
Proposition 2.4 (birthday attack on a family of permutations viewed as a PRF) and Proposition A.1
(birthday bounds) (not read; unverified). -/
theorem_wanted birthday_distinguisher_against_block_cipher :
    (∀ (b : ℕ), 1 ≤ b → ∀ (K : Type) [Fintype K] [Nonempty K]
        (E : K → Equiv.Perm (Fin b → Bool)) (Q : ℕ) (ι : Fin Q → Fin b → Bool),
        Function.Injective ι →
        let N : ℕ := 2 ^ b
        let D : Unit → OracleComp (Fin b → Bool) (Fin b → Bool) Bool := fun _ =>
          (List.ofFn ι).foldr
            (fun x k answers => OracleComp.query x fun y => k (answers ++ [y]))
            (fun answers => OracleComp.done !decide answers.Nodup) []
        prfReal (fun k => ⇑(E k)) D true = 0 ∧
        prfAdvantage (fun k => ⇑(E k)) D = 1 - (N.descFactorial Q : ℝ) / (N : ℝ) ^ Q ∧
        1 - Real.exp (-((Q : ℝ) * (Q - 1) / (2 * N))) ≤ prfAdvantage (fun k => ⇑(E k)) D ∧
        (1 ≤ Q → (Q : ℝ) ≤ Real.sqrt (2 * N) →
          0.316 * ((Q : ℝ) * (Q - 1) / N) ≤ prfAdvantage (fun k => ⇑(E k)) D ∧
          (Q : ℝ) * (Q - 1) / (4 * N) ≤ 0.316 * ((Q : ℝ) * (Q - 1) / N))) ∧
    ∀ (κ b : ℕ → ℕ) (F : CipherFamily κ b), (uniformBlockCipher κ b).1.1 F →
      (∀ᶠ n in Filter.atTop, 1 ≤ b n) →
      (∃ p : Polynomial ℕ, ∃ᶠ n in Filter.atTop, 2 ^ b n ≤ p.eval n) →
      ∃ coins : Polynomial ℕ,
        ¬ PRFSecure (K := fun n => Fin (κ n) → Bool) (X := fun n => Fin (b n) → Bool)
          (Y := fun n => Fin (b n) → Bool) (S := fun n => Fin (coins.eval n) → Bool)
          (fun n k x => F n k x) (PPTForward b coins)

end WantedExt.ComputerScience.BirthdayDistinguisherWanted
