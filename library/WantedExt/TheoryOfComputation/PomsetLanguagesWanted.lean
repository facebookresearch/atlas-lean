/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Automata.Pomset.Automaton
public import CSLibExt.Computability.Automata.Pomset.Grammar

/-!
# Correspondences for pomset languages

Kappé, Brunet, Luttik, Silva and Zanasi, *On series-parallel pomset languages: rationality,
context-freeness and automata*, J. Log. Algebr. Methods Program. 103 (2019), 130–153,
Theorems 4.9, 5.23 and 6.1, <https://arxiv.org/abs/1812.03058v2>. All four statements assert
exact equality of languages of pomsets, not equality of sets of linearizations. The Kleene
correspondence concerns structural restrictions; the grammar correspondence instead concerns
finite state sets and imposes no well-nestedness restriction.
-/

public section

namespace Cslib.Pomset

universe u

/-- Theorem 4.9: every state of a well-nested, finitely supported PA has a denoting
series-parallel rational expression. The whole state set can be infinite. -/
public theorem_wanted exists_expression_of_wellNested {α Q : Type*} [Finite α]
    (A : PA Q α) (t : A.Terminals) (hn : A.WellNested t) (hf : A.FinitelySupported t.sink)
    (q : Q) : ∃ e : Expr α, e.denote = A.language q

/-- Theorem 5.23: every spr-expression is recognized at a state of a well-nested, finitely
supported PA. -/
public theorem_wanted exists_wellNested_of_expression {α : Type u} [Finite α] (e : Expr α) :
    ∃ (Q : Type u) (A : PA Q α) (t : A.Terminals) (q : Q),
      A.WellNested t ∧ A.FinitelySupported t.sink ∧ A.language q = e.denote

/-- Theorem 6.1, automaton to grammar: for each state of an unrestricted finite PA there
is a finite context-free pomset grammar for the same language. -/
public theorem_wanted exists_grammar_of_finite_pa {α Q : Type*} [Finite α] [Finite Q]
    (A : PA Q α) (q : Q) : ∃ (n : ℕ) (G : Grammar (Fin n) α), G.language = A.language q

/-- Theorem 6.1, grammar to automaton: every finite context-free pomset grammar is recognized
at some state of an unrestricted finite PA. -/
public theorem_wanted exists_finite_pa_of_grammar {α N : Type*} [Finite α] [Finite N]
    (G : Grammar N α) : ∃ (n : ℕ) (A : PA (Fin n) α) (q : Fin n), A.language q = G.language

end Cslib.Pomset
