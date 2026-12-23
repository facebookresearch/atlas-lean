/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Languages.ContextFree.FirstFollow

/-!
# NULLABLE, FIRST, FOLLOW and LL(1) tables

For a reduced grammar, the three least fixed points agree with derivations, and a partial
LL(1) table can represent all and only the predicted right-hand sides exactly when no cell
has a conflict.
-/

namespace Cslib.Language

/-- Let $G$ be a context-free grammar with finite terminal and nonterminal alphabets and start
symbol $S$. Every nonterminal is reachable from $S$ and derives a terminal word. The end marker
$\$$ is a terminal absent from all right-hand sides. The finiteness and end-marker hypotheses
retain the grammar conventions even though the fixed-point operators take arbitrary alphabets
and a designated terminal.

For any symbol $X$ and terminal $a$ (including $\$$), the least fixed points satisfy:
$X$ is nullable exactly when $X \Rightarrow^* \varepsilon$;
$a \in \mathrm{FIRST}(X)$ exactly when $X \Rightarrow^* a\beta$ for some sentential form $\beta$;
and $a \in \mathrm{FOLLOW}(X)$ exactly when $S\$ \Rightarrow^* \alpha X a\beta$ for some
sentential forms $\alpha,\beta$.

A cell $(A,a)$ predicts $\gamma$ exactly when $A \to \gamma$ is a production and either
$a \in \mathrm{FIRST}(\gamma)$ or $\gamma \Rightarrow^* \varepsilon$ and
$a \in \mathrm{FOLLOW}(A)$. In the right-hand-side formulation, $G$ is LL(1) if a partial table
returns precisely these predictions. Such a table exists if and only if no cell predicts two
distinct right-hand sides. An empty cell is different from a prediction of the empty word.

Source: [S. Lasser, C. Casinghino, K. Fisher and C. Roux, *A verified LL(1) parser generator*
(§§2.3–2.4, Figures 2–6)][lasser2019verifiedll1] (not read; unverified), for the lookahead
and table conventions. -/
theorem_wanted nullable_first_follow_and_ll1 {T : Type*} [Finite T]
    (g : ContextFreeGrammar T) [Finite g.NT] (eof : T) (hg : IsTrim g) (_heof : IsEndMarker g eof) :
    (∀ X : Symbol T g.NT, X ∈ nullableSet g ↔ g.Derives [X] []) ∧
    (∀ (X : Symbol T g.NT) (a : T), a ∈ firstSet g X ↔
      ∃ β, g.Derives [X] (.terminal a :: β)) ∧
    (∀ (X : Symbol T g.NT) (a : T), a ∈ followSet g eof X ↔
      ∃ α β : List (Symbol T g.NT),
        g.Derives [.nonterminal g.initial, .terminal eof] (α ++ [X, .terminal a] ++ β)) ∧
    (∀ (A : g.NT) (a : T) (γ : List (Symbol T g.NT)),
      ContextFreeRule.mk A γ ∈ predictiveTable g eof A a ↔
        ContextFreeRule.mk A γ ∈ g.rules ∧
          (a ∈ firstOfForm g γ ∨ (g.Derives γ [] ∧ a ∈ followSet g eof (.nonterminal A)))) ∧
    ((∃ table : g.NT → T → Option (List (Symbol T g.NT)), ∀ A a γ,
        table A a = some γ ↔ ContextFreeRule.mk A γ ∈ predictiveTable g eof A a) ↔
      IsConflictFree g eof)

end Cslib.Language
