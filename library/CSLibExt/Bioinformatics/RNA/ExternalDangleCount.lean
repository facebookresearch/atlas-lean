/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Relation
public import Mathlib.SetTheory.Cardinal.Finite

namespace Cslib.Bioinformatics.RNA.ExternalDangleCount

@[expose] public section

set_option autoImplicit false

/-- **External-dangle-annotated structure count.** For minimum hairpin size $1$, let
$\Sigma=\{\bullet,\mathtt{(},\mathtt{)},5,3\}$. The count at length $n$ is
$S_n=\#\{w\in\Sigma^n : S\Rightarrow_{G_5}^{*}w\}$, where each step replaces one occurrence
of a nonterminal by the right side of one of its productions. Each terminal occupies one
position. A mark $5$ immediately precedes an opening bracket, and a mark $3$ immediately
follows a closing bracket. Different terminal words count separately, but different
derivations of the same word do not.

Source: É. Fusy and P. Clote, *Combinatorics of locally optimal RNA secondary structures*
(2011); locations in arXiv:1112.4610v3, Theorem 2. -/
noncomputable def externalDangleCount (n : ℕ) : ℕ :=
  -- A period represents an unpaired base; C represents M₁ and H the hairpin run.
  let branches : List String := ["B", "5B", "B3", "5B3"]
  let rules : List (String × String) :=
    [("S", "."), ("S", "S."), ("B", "(H)"), ("B", "(MC)"),
     ("M", "C"), ("M", "UC"), ("M", "MC"), ("C", "C."),
     ("H", "."), ("H", "HU"), ("U", "."), ("U", "U.")] ++
    ((["", "S"] : List String).flatMap fun s =>
      branches.map fun b => ("S", s ++ b)) ++
    (branches.map fun b => ("C", b)) ++
    ((["", "5", "U5", "U"] : List String).flatMap fun l =>
      (["", "3", "3U", "U"] : List String).map fun r =>
        ("B", "(" ++ l ++ "B" ++ r ++ ")"))
  let step (x y : String) : Prop :=
    ∃ p ∈ rules, ∃ l r : String,
      x = l ++ p.1 ++ r ∧ y = l ++ p.2 ++ r
  Nat.card {w : String // w.length = n ∧
    (∀ a ∈ w.toList, a ∈ ".()53".toList) ∧ Relation.ReflTransGen step "S" w}

end

end Cslib.Bioinformatics.RNA.ExternalDangleCount
