/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.UnificationForFinitelyPresentedAlgebrasDefs
public import CSLibExt.Computability.Decidability.Basic
public import Cslib.Foundations.Relation.Defs
public import MathlibExt.Logic.TermRewritingSystems

/-!
# Termination of term rewriting is undecidable

For finite term rewriting systems over finite signatures, it is undecidable whether every
reduction starting from a given term is finite, and whether the rewrite relation is terminating.

A finite signature is a list `ar` of natural numbers. Its function symbols are the indices
`s < |ar|`, the symbol `s` having arity `ar[s]`, and it has no relation symbols; this is the
language `lang ar` of `CSLibExt.Complexity.NPComplete.UnificationForFinitelyPresentedAlgebrasDefs`.
Terms over it have their variables in `ℕ`. A finite term rewriting system is a list `R` of rules,
pairs `(l, r)` of terms, that is a system for
`FirstOrder.Language.TermRewritingWanted.termRewritingSemantics`: no left side `l` is a variable
and every variable of `r` occurs in `l`. Its rewrite relation is that semantics' step relation,
the least relation containing every substitution instance of every rule and closed under
replacement in one argument of a function symbol.

A machine reads a signature as its list of arities and a term as its token list `tokens id t`:
Mathlib's prefix encoding `Term.listEncode t`, written with `(0, x)` for the variable `x` and
`(1, s)` for the function symbol `s`. Mathlib's prefix encoding is injective
(`FirstOrder.Language.Term.listEncode_injective`), and the signature fixes the arity of every
symbol, so different systems or terms over the same signature have different token lists (not
proved here). Undecidability is stated as for promise problems: no predicate decidable by a
multi-stack machine agrees with the termination property on the encodings of all finite term
rewriting systems and terms; on other inputs the predicate is unconstrained.

## Main statements

* `Cslib.AutomatedReasoning.TermRewriting.termination_undecidable`: both termination problems
  are undecidable.

## References

* U. Waldmann, *Automated Reasoning*, lecture notes, Max Planck Institute for Informatics,
  winter semester 2019/20, <https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf>,
  Section 4.5, Proposition 4.17 and its proof sketch, p. 114.
-/

@[expose] public section

namespace Cslib.AutomatedReasoning.TermRewriting

open FirstOrder.Language.TermRewritingWanted (termRewritingSemantics)
open MetaMathlibExt.Complexity.NPComplete.UnificationForFinitelyPresentedAlgebras (lang tokens)
open Cslib.Decidability (TM2Decidable)

/-- **Termination of term rewriting is undecidable.** Consider finite term rewriting systems over
finite signatures, given to multi-stack Turing machines by their arity lists and token lists. Both
of the following problems are undecidable:

1. given a finite term rewriting system $R$ and a term $t$, whether every $\to_R$-reduction
   starting from $t$ is finite;
2. given a finite term rewriting system $R$, whether $\to_R$ is terminating.

Here a finite signature is a list $a = (a_0, \dots, a_{k-1})$ of natural numbers: its function
symbols are $0, \dots, k - 1$, the symbol $s$ of arity $a_s$, and it has no relation symbols.
Terms over it have their variables in $\mathbb{N}$. A finite term rewriting system over it is a
finite list $R$ of rules $(l, r)$, pairs of terms in which $l$ is not a variable and every
variable of $r$ occurs in $l$, and $\to_R$ is the least relation on terms that contains every
substitution instance $(l\sigma, r\sigma)$ of every rule and is closed under replacement in one
argument of a function symbol. A term is encoded by its token list, its prefix notation with the
token $(0, x)$ for the variable $x$ and $(1, s)$ for the function symbol $s$, and a system by the
list of the pairs of token lists of its rules. A multi-stack Turing machine reads an input as the
binary numeral of its standard primitive recursive code, built from those of lists, pairs and
natural numbers.

For problem 1, there is no predicate $p$ on triples of a list of natural numbers, a list of pairs
of token lists and a token list that is decidable by a multi-stack Turing machine and satisfies
the following for every finite signature $a$, every finite term rewriting system $R$ over $a$ and
every term $t$ over $a$: $p$ holds at the encodings of $a$, $R$ and $t$ if and only if $t$ is
accessible for the inverse of $\to_R$, that is, there is no infinite reduction
$t \to_R t_1 \to_R t_2 \to_R \cdots$. For problem 2, there is no predicate $p$ on pairs of a
list of natural numbers and a list of pairs of token lists that is decidable by a multi-stack
Turing machine and satisfies the following for every finite signature $a$ and every finite term
rewriting system $R$ over $a$: $p$ holds at the encodings of $a$ and $R$ if and only if the
inverse of $\to_R$ is well founded on the terms over $a$, that is, there is no infinite reduction
$t_0 \to_R t_1 \to_R t_2 \to_R \cdots$ of terms over $a$. On inputs that encode no such
signature, system and term, $p$ is unconstrained.

Source: U. Waldmann, *Automated Reasoning*, lecture notes, Max Planck Institute for Informatics,
winter semester 2019/20, <https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf>, Section
4.5, Proposition 4.17 and its proof sketch, p. 114. -/
public theorem_wanted termination_undecidable :
    (¬∃ p : List ℕ × List (List (ℕ × ℕ) × List (ℕ × ℕ)) × List (ℕ × ℕ) → Prop,
      TM2Decidable p ∧
        ∀ (ar : List ℕ) (R : List ((lang ar).Term ℕ × (lang ar).Term ℕ))
          (t : (lang ar).Term ℕ), (termRewritingSemantics (lang ar) ℕ).isSystem {r | r ∈ R} →
            (p (ar, R.map (fun r => (tokens id r.1, tokens id r.2)), tokens id t) ↔
              Relation.SN ((termRewritingSemantics (lang ar) ℕ).step {r | r ∈ R}) t)) ∧
    ¬∃ p : List ℕ × List (List (ℕ × ℕ) × List (ℕ × ℕ)) → Prop,
      TM2Decidable p ∧
        ∀ (ar : List ℕ) (R : List ((lang ar).Term ℕ × (lang ar).Term ℕ)),
          (termRewritingSemantics (lang ar) ℕ).isSystem {r | r ∈ R} →
            (p (ar, R.map (fun r => (tokens id r.1, tokens id r.2))) ↔
              Relation.Terminating ((termRewritingSemantics (lang ar) ℕ).step {r | r ∈ R}))

end Cslib.AutomatedReasoning.TermRewriting
