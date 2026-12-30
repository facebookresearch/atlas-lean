/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.ContextFreeGrammar

@[expose] public section

namespace CSLibExt.ComputerScience.CykTable

/-- **CYK table for position domains.** Given a grammar $H$ and position domains
$D_1,\ldots,D_n$, start with empty cells and fill the spans $0\le i<j\le n$ in order of
increasing length $j-i$. When $j=i+1$, a seed is a nonterminal $B$ with a rule $B\to a$
for some $a\in D_j$. On a longer span, a seed is a nonterminal $B$ with a rule $B\to CE$
and a split $i<k<j$ such that $C\in V[i,k]$ and $E\in V[k,j]$. In either case,
$A\in V[i,j]$ exactly when a chain of zero or more unit rules leads from $A$ to a seed.
Cells outside these spans remain empty. -/
def cykTable {α : Type*} {n : ℕ} (H : ContextFreeGrammar α)
    (domains : Fin n → Finset α) : ℕ → ℕ → Set H.NT :=
  let unitStep (A B : H.NT) : Prop :=
    (⟨A, [Symbol.nonterminal B]⟩ : ContextFreeRule α H.NT) ∈ H.rules
  let lexicalSeed (i : ℕ) (B : H.NT) : Prop :=
    ∃ p : Fin n, p.val = i ∧ ∃ a ∈ domains p,
      (⟨B, [Symbol.terminal a]⟩ : ContextFreeRule α H.NT) ∈ H.rules
  let binarySeed (V : ℕ → ℕ → Set H.NT) (i j : ℕ) (B : H.NT) : Prop :=
    ∃ (k : ℕ) (C E : H.NT), i < k ∧ k < j ∧
      (⟨B, [Symbol.nonterminal C, Symbol.nonterminal E]⟩ : ContextFreeRule α H.NT) ∈
        H.rules ∧ C ∈ V i k ∧ E ∈ V k j
  let fillRow (V : ℕ → ℕ → Set H.NT) (d i j : ℕ) : Set H.NT :=
    if j = i + (d + 1) ∧ j ≤ n then
      {A | ∃ B, Relation.ReflTransGen unitStep A B ∧
        (if d = 0 then lexicalSeed i B else binarySeed V i j B)}
    else V i j
  (List.range n).foldl fillRow (fun _ _ => ∅)

end CSLibExt.ComputerScience.CykTable
