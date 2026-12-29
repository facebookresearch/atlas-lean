/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Multiset.AddSub
public import MathlibExt.Combinatorics.Enumerative.RootedBinaryTreeCount

/-!
# Cherries of labelled planar trees: definitions

The definitions of `WantedExt.Biology.Phylo2VecWanted` that proved modules use: the cherries of a
planar tree whose leaves carry a label and a cluster, and the cherry with the highest label. They
are moved here unchanged, with their names, so that proved modules can import them;
`WantedExt.Biology.Phylo2VecWanted` imports this module.
-/

@[expose] public section

namespace WantedExt.Biology.Phylo2VecWanted

open MathlibExt.Biology.Phylogenetics.TreeCount

/-- Current cherries, recording their higher label and original descendant cluster. -/
def cherries : PlaneTree (ℕ × Multiset ℕ) → List (ℕ × Multiset ℕ)
  | .leaf _ => []
  | .node (.leaf a) (.leaf b) => [(max a.1 b.1, a.2 + b.2)]
  | .node l r => cherries l ++ cherries r

/-- Among the current cherries, the one whose higher leaf label is largest (`none` if the tree has
no cherry). -/
def highestCherry (t : PlaneTree (ℕ × Multiset ℕ)) : Option (ℕ × Multiset ℕ) :=
  (cherries t).foldl (fun best c =>
    match best with
    | none => some c
    | some b => some (if b.1 < c.1 then c else b)) none

end WantedExt.Biology.Phylo2VecWanted
