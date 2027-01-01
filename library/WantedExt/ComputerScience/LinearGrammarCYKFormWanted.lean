/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.ComputerScience.GrammarConstraint
public import CSLibExt.ComputerScience.LinearGrammarCYKForm
public import Mathlib.Logic.Function.Iterate

@[expose] public section

namespace WantedExt.ComputerScience.LinearGrammarCYKFormWanted

open Cslib.Algorithms.Lean.GrammarConstraint
open Cslib.ComputerScience.LinearGrammarCYKForm (normalizationStep)

/-- **Linear-size CYK form for linear grammars.** Let the input list contain each
production of a context-free grammar $G$ exactly once. Each right-hand side is nonempty
and contains at most one nonterminal. Count symbols on both sides, so that
$|G|=\sum_{(A\to w)\in P(G)}(1+|w|)$.

Starting with no output, the scan finishes in at most $1+2|G|$ steps. Each step takes
constant time with unit-cost list-cell operations and indexed symbols. The output lists
each production of a grammar $H$ exactly once. The inclusion of the old nonterminal
names preserves the start symbol, the terminal alphabet is unchanged, $L(H)=L(G)$,
and $|H|\le 5|G|$. Every production has the form $A\to a$, $A\to B$, or $A\to BC$.
Exactly one child of a binary rule has a lexical tag, and its sole production emits
one terminal.

Source: G. Katsirelos, S. Maneth, N. Narodytska, and T. Walsh, *Restricted Global
Grammar Constraints*, CP 2009, doi:10.1007/978-3-642-04244-7_40; locations in
arXiv:0906.5233v1, §2 and §4, Theorem 3 and its proof. -/
theorem_wanted linear_size_cyk_form {α : Type*} (G : ContextFreeGrammar α)
    (_hlinear : ∀ r ∈ G.rules,
      (r.output.filter (fun
        | .terminal _ => false
        | .nonterminal _ => true)).length ≤ 1)
    (_hnonempty : ∀ r ∈ G.rules, r.output ≠ [])
    (rs : List (ContextFreeRule α G.NT))
    (_henum : (rs : Multiset (ContextFreeRule α G.NT)) = G.rules.val) :
    ∃ (t k : ℕ) (out : List (ContextFreeRule α (G.NT ⊕ (Bool × ℕ))))
        (P : Finset (ContextFreeRule α (G.NT ⊕ (Bool × ℕ)))),
      let H : ContextFreeGrammar α := ⟨G.NT ⊕ (Bool × ℕ), Sum.inl G.initial, P⟩
      t ≤ 1 + 2 * symbolSize G ∧
      (normalizationStep (T := α) (N := G.NT))^[t] (rs, none, 0, []) =
        ([], none, k, out) ∧
      (out : Multiset (ContextFreeRule α H.NT)) = P.val ∧
      H.language = G.language ∧
      symbolSize H ≤ 5 * symbolSize G ∧
      ∀ r ∈ H.rules,
        (∃ a : α, r.output = [.terminal a]) ∨
        (∃ B : H.NT, r.output = [.nonterminal B]) ∨
        ∃ (j : ℕ) (D : H.NT) (a : α),
          let Y : H.NT := Sum.inr (true, j)
          (∀ i : ℕ, D ≠ Sum.inr (true, i)) ∧
          (r.output = [.nonterminal Y, .nonterminal D] ∨
            r.output = [.nonterminal D, .nonterminal Y]) ∧
          ∀ s : ContextFreeRule α H.NT,
            (s ∈ H.rules ∧ s.input = Y) ↔ s = ⟨Y, [.terminal a]⟩

end WantedExt.ComputerScience.LinearGrammarCYKFormWanted
