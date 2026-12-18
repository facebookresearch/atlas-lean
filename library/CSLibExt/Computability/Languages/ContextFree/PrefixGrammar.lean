/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.Basic
public import Mathlib.InformationTheory.Coding.PrefixFree

/-!
# Prefix grammars and right-linear grammars

Two classes of context-free grammars (Mathlib's `ContextFreeGrammar`):

* `Cslib.Language.IsPrefixGrammar`: the language generated from each nonterminal
  (`Cslib.Language.languageFrom`) is prefix-free (`InformationTheory.IsPrefixFree`).
* `Cslib.Language.IsRightLinear`: in the right-hand side of each production, every symbol except
  possibly the last one is a terminal.

## Main results

* `Cslib.Language.IsPrefixGrammar.isPrefixFree_language`: a prefix grammar generates a prefix-free
  language.

## References

* Z. Ésik, *An undecidable property of context-free linear orders*, *Information Processing
  Letters* 111(3), 2011, pp. 107–109, doi:10.1016/j.ipl.2010.10.018; read as arXiv:1004.1736v1
  (*An undecidable property of context-free languages*), <https://arxiv.org/abs/1004.1736v1>:
  the definitions of Section 2, in the numbering of that version.
-/

@[expose] public section

namespace Cslib.Language

variable {T : Type*}

/-- **Prefix grammar.** A context-free grammar $G$ with terminals $T$ is a *prefix grammar* if, for
every nonterminal $A$ of $G$, the language $L(G, A) = \{w \in T^* : A \Rightarrow^* w\}$ generated
from $A$ is prefix-free: whenever $u, v \in L(G, A)$ and $u$ is a prefix of $v$, then $u = v$.

Source: Z. Ésik, *An undecidable property of context-free linear orders*, *Information Processing
Letters* 111(3), 2011, pp. 107–109, doi:10.1016/j.ipl.2010.10.018; read as arXiv:1004.1736v1
(*An undecidable property of context-free languages*), <https://arxiv.org/abs/1004.1736v1>:
Section 2, p. 2, in the numbering of that version. -/
def IsPrefixGrammar (G : ContextFreeGrammar T) : Prop :=
  ∀ A : G.NT, InformationTheory.IsPrefixFree (languageFrom G A)

/-- **Right-linear grammar.** A context-free grammar $G$ with terminals $T$ is *right-linear* if,
in the right-hand side of every production of $G$, every symbol except possibly the last one is
a terminal.

Source: Z. Ésik, *An undecidable property of context-free linear orders*, *Information Processing
Letters* 111(3), 2011, pp. 107–109, doi:10.1016/j.ipl.2010.10.018; read as arXiv:1004.1736v1
(*An undecidable property of context-free languages*), <https://arxiv.org/abs/1004.1736v1>:
Section 2, p. 2, in the numbering of that version. -/
def IsRightLinear (G : ContextFreeGrammar T) : Prop :=
  ∀ r ∈ G.rules, ∀ s ∈ r.output.dropLast, ∃ a : T, s = Symbol.terminal a

/-- **A prefix grammar generates a prefix-free language.** Let $G$ be a context-free grammar with
terminals $T$. If $G$ is a prefix grammar, then the language $L(G)$ that $G$ generates from its
initial nonterminal is prefix-free: whenever $u, v \in L(G)$ and $u$ is a prefix of $v$, then
$u = v$.

Source: derived here, from the definitions of prefix grammars and of the language of a grammar in
Z. Ésik, *An undecidable property of context-free linear orders*, *Information Processing Letters*
111(3), 2011, pp. 107–109, doi:10.1016/j.ipl.2010.10.018; read as arXiv:1004.1736v1 (*An undecidable
property of context-free languages*), <https://arxiv.org/abs/1004.1736v1>: Section 2, p. 2. -/
theorem IsPrefixGrammar.isPrefixFree_language {G : ContextFreeGrammar T}
    (h : IsPrefixGrammar G) : InformationTheory.IsPrefixFree G.language :=
  h G.initial

end Cslib.Language
