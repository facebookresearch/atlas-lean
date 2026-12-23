/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.Parsimony

/-!
# Fitch's top-down labeling
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.Phylogenetics.Parsimony

open FelsensteinPruning Tree

variable {L S R : Type*} [DecidableEq S]

/-- **Fitch's top-down labeling** of the non-root nodes of a rooted binary tree `t` with observed
leaf states `σ` and root state `s`, for a state type with decidable equality. Edge weights are
ignored. Write `F(u)` for the candidate set returned by `fitch σ u`. The choice function `ch`
selects an element from every nonempty finite set of states and is arbitrary on the empty set.
A leaf has the empty labeling. At each internal node, a child `u` gets the parent's state if it
belongs to `F(u)`, or `ch.val (F(u))` otherwise, and its subtree is labeled with that child state
as root. Omitting `s` chooses `ch.val (F(t))`.

Source: [*Algorithms for Phylogenetic Reconstructions* (Bielefeld University lecture notes,
§5.2, p. 28, step 2)][bielefeld2019phylogenetic] (not read; unverified). -/
def fitchLabeling (σ : L → S)
    (ch : {choose : Finset S → S // ∀ A : Finset S, A.Nonempty → choose A ∈ A})
    (t : Tree L S R) (s : S := ch.val (fitch σ t).1) : Labeling t :=
  match t with
  | leaf _ => PUnit.unit
  | node _ l _ r =>
    let fl := (fitch σ l).1
    let fr := (fitch σ r).1
    let a := if s ∈ fl then s else ch.val fl
    let b := if s ∈ fr then s else ch.val fr
    ((a, fitchLabeling σ ch l a), (b, fitchLabeling σ ch r b))
termination_by structural t

end Cslib.Bioinformatics.Phylogenetics.Parsimony
