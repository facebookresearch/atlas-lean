/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.TheoryOfComputation.FischerRabinRealAdditionWanted
public import WantedExt.TheoryOfComputation.PresburgerProofLengthWanted

@[expose] public section

namespace Cslib.Logic.RealAdditionProofLengthWanted

open FirstOrder FirstOrder.Language
open Cslib.Logic.FischerRabinRealAdditionWanted Cslib.Logic.PresburgerProofLengthWanted

/-- **Exponential lower bound on proof length for real addition.** There is a real constant
$d > 0$ that works for all the following choices. Embed the first-order language of addition
with equality into a language $L$ by an injective map $\iota$. Assign natural number codes to
its symbols, injectively for functions and for relations separately at each arity.

Let $AX$ be a set of $L$-sentences such that for every sentence $\varphi$ in the original
language, $\iota(\varphi)$ has a proof from $AX$ if and only if $\varphi$ is true in
$(\mathbb R,+)$. Require a finite TM2 machine that, in time polynomial in the input length,
accepts exactly the binary codes of axioms of $AX$ and rejects all other words.

Then there is a natural threshold $n_0$, possibly depending on these choices, such that for
every natural $n > n_0$ some sentence true in $(\mathbb R,+)$ has length exactly $n$ and every
proof of its translation from $AX$ has length strictly greater than $2^{dn}$.

Sentence length counts bits of the real-addition prefix code before translation, with bound
variables numbered from the innermost binder. A proof (`IsProof`) is a list of sequents for
classical natural deduction with equality, with axioms available in any context and the
translated conclusion in the empty context. Premises can be shared by index. `proofLength`
counts bits of the whole list, including contexts, conclusions, rule tags, parameters and
premise indices, using the same symbol codes as the axiom recogniser.

Source: The ATLAS roadmap page `real-addition-has-long-proofs` cites
[M. J. Fischer and M. O. Rabin, *Super-exponential complexity of Presburger arithmetic*
(MIT Project MAC Technical Memorandum 43, 1974, abstract and Section 1,
Theorem 4)][fischer1974presburger] (not read; unverified). -/
public theorem_wanted real_addition_proof_length : ∃ d : ℝ, 0 < d ∧
    ∀ (L : Language) (ι : RALang →ᴸ L)
      (fc : ∀ n, L.Functions n → ℕ) (rc : ∀ n, L.Relations n → ℕ),
      ι.Injective → (∀ n, Function.Injective (fc n)) →
      (∀ n, Function.Injective (rc n)) → ∀ AX : L.Theory,
      (∀ φ : RALang.Sentence,
        (∃ p : List (ProofLine L), IsProof AX (ι.onSentence φ) p) ↔ φ ∈ RATheory) →
      PolynomialTimeAxioms fc rc AX → ∃ n₀ : ℕ, ∀ n > n₀,
        ∃ φ : RALang.Sentence, sentenceLength φ = n ∧ φ ∈ RATheory ∧
          ∀ p : List (ProofLine L), IsProof AX (ι.onSentence φ) p →
            (2 : ℝ) ^ (d * (n : ℝ)) < (proofLength fc rc p : ℝ)

end Cslib.Logic.RealAdditionProofLengthWanted
