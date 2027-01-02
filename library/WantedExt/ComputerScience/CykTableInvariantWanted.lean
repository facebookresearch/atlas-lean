/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.ComputerScience.CykTable
public import CSLibExt.ComputerScience.GrammarConstraint

@[expose] public section

namespace WantedExt.ComputerScience.CykTableInvariantWanted

/-- **The CYK table invariant for position domains.** Let $H$ be a context-free grammar
whose finite set of productions consists of rules of the forms $A\to a$, $A\to B$, and
$A\to BC$. Let $D_1,\ldots,D_n$ be finite position domains with $n\ge 1$. For every span
$0\le i<j\le n$ and every nonterminal $A$, the CYK cell $V[i,j]$ contains $A$ if and only
if $A$ derives a terminal word $a_{i+1}\cdots a_j$ with $a_p\in D_p$ for every $i<p\le j$.

Source: G. Katsirelos, S. Maneth, N. Narodytska, and T. Walsh,
*Restricted Global Grammar Constraints*, CP 2009; locations in arXiv:0906.5233v1, §2 and
§4, Theorem 3 and its proof. -/
theorem_wanted cyk_table_invariant {α : Type*} (H : ContextFreeGrammar α)
    (_hforms : ∀ r ∈ H.rules,
      (∃ a : α, r.output = [Symbol.terminal a]) ∨
      (∃ B : H.NT, r.output = [Symbol.nonterminal B]) ∨
      (∃ B C : H.NT, r.output = [Symbol.nonterminal B, Symbol.nonterminal C]))
    {n : ℕ} (_hn : 0 < n) (domains : Fin n → Finset α)
    (i ℓ : ℕ) (_hpos : 0 < ℓ) (hbound : i + ℓ ≤ n) (A : H.NT) :
    A ∈ CSLibExt.ComputerScience.CykTable.cykTable H domains i (i + ℓ) ↔
      ∃ w ∈ Cslib.Language.languageFrom H A,
        w ∈ Cslib.Algorithms.Lean.GrammarConstraint.domainProduct
          (fun p : Fin ℓ => domains (Fin.castLE hbound (Fin.natAdd i p)))

end WantedExt.ComputerScience.CykTableInvariantWanted
