/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Relation
public import Mathlib.SetTheory.Cardinal.Finite

namespace Cslib.Bioinformatics.RNA.MarkhamZukerDangleCount

@[expose] public section

set_option autoImplicit false

/-- **Markham–Zuker word count.** For the grammar $G_4$ with minimum hairpin size
$\theta=1$, let $\Sigma=\{\bullet,\mathtt{(},\mathtt{)},5,3\}$. The number of
dangle-annotated structures of length $n$ at zero energy is
$$S_n=\#\{w\in\Sigma^n:S\Rightarrow_{G_4}^{*}w\}.$$
A step replaces one nonterminal by the right side of one of its productions, leaving
the prefix and suffix unchanged. Each terminal word contributes once, regardless of
how many derivations reach it.

Source: É. Fusy and P. Clote, *Combinatorics of locally optimal RNA secondary
structures*, arXiv:1112.4610 (2011); locations in arXiv:1112.4610v3, grammar $G_4$. -/
noncomputable def dangleStructureCount (n : ℕ) : ℕ :=
  -- A period denotes an unmarked base, C denotes M₁, and H denotes the hairpin run.
  let rules : List (Char × String) :=
    [('S', "."), ('S', "S."),
     ('S', "B"), ('S', "SB"), ('S', "5B"), ('S', "S5B"),
     ('S', "B3"), ('S', "SB3"), ('S', "5B3"), ('S', "S5B3"),
     ('B', "(H)"), ('B', "(B)"), ('B', "(UB)"), ('B', "(BU)"), ('B', "(UBU)"),
     ('B', "(MC)"), ('B', "(3MC)"), ('B', "(MC5)"), ('B', "(3MC5)"),
     ('M', "C"), ('M', "UC"), ('M', "MC"),
     ('C', "C."), ('C', "B"), ('C', "5B"), ('C', "B3"), ('C', "5B3"),
     ('H', "."), ('H', "HU"),
     ('U', "."), ('U', "U.")]
  let step : List Char → List Char → Prop := fun u v =>
    ∃ l r : List Char, ∃ p ∈ rules,
      u = l ++ [p.1] ++ r ∧ v = l ++ p.2.toList ++ r
  Nat.card {w : List Char // w.length = n ∧
    (∀ a ∈ w, a ∈ ['.', '(', ')', '5', '3']) ∧
    Relation.ReflTransGen step ['S'] w}

end

end Cslib.Bioinformatics.RNA.MarkhamZukerDangleCount
