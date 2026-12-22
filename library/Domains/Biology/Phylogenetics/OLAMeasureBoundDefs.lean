/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Logic.Embedding.Basic
public import MathlibExt.Combinatorics.Enumerative.RootedBinaryTreeCount

/-!
# Planar trees, restrictions and least ranks: definitions

The definitions of `WantedExt.Biology.OLAMeasureBoundWanted` on planar trees `PlaneTree (Fin n)`
that proved modules use: the taxa and the clusters of a tree, its restriction to a set of taxa,
the subtree at the sibling of a leaf, the taxa of the first ranks of an ordering, and the least
rank of a taxon of a tree. They are moved here unchanged, with their names, so that proved modules
can import them; `WantedExt.Biology.OLAMeasureBoundWanted` imports this module.
-/

@[expose] public section

namespace WantedExt.Biology.OLAMeasureBoundWanted

open MathlibExt.Biology.Phylogenetics.TreeCount (PlaneTree)

/-- The taxa appearing in the tree. -/
def taxa {n : ℕ} : PlaneTree (Fin n) → Finset (Fin n)
  | .leaf i => {i}
  | .node l r => taxa l ∪ taxa r

/-- The clusters (clades) of the tree: the taxa below each vertex. -/
def clusters {n : ℕ} : PlaneTree (Fin n) → Finset (Finset (Fin n))
  | .leaf i => {{i}}
  | .node l r => insert (taxa l ∪ taxa r) (clusters l ∪ clusters r)

/-- The restriction `T|S`: prune the leaves outside `S`, suppressing vertices left
with a single child. This is `none` when no leaf survives. -/
def restrict {n : ℕ} (T : PlaneTree (Fin n)) (S : Finset (Fin n)) :
    Option (PlaneTree (Fin n)) :=
  match T with
  | .leaf i => if i ∈ S then some (.leaf i) else none
  | .node l r =>
    match restrict l S, restrict r S with
    | some l', some r' => some (.node l' r')
    | some l', none => some l'
    | none, some r' => some r'
    | none, none => none

/-- The subtree rooted at the sibling of the leaf `x`: the other child subtree of
`x`'s parent. Returns junk when `x` has no sibling in the tree. -/
def siblingSubtree {n : ℕ} : PlaneTree (Fin n) → Fin n → PlaneTree (Fin n)
  | .leaf i, _ => .leaf i
  | .node l r, x =>
    if x ∈ l.leaves then
      match l with
      | .leaf _ => r
      | .node _ _ => siblingSubtree l x
    else
      match r with
      | .leaf _ => l
      | .node _ _ => siblingSubtree r x

/-- The taxa of the first `j + 1` ranks under `σ`: `σ⁻¹(0), …, σ⁻¹(j)`. -/
def prefixTaxa {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n) : Finset (Fin n) :=
  (Finset.univ.filter (fun k : Fin n => k.val ≤ j.val)).map σ.symm.toEmbedding

/-- The least `σ`-rank among the taxa of `T`: the step at which the first leaf below
`T` is adjoined. Returns `0` when `T` has no taxa (junk case). -/
def minRank {n : ℕ} (T : PlaneTree (Fin n)) (σ : Equiv.Perm (Fin n)) : ℕ :=
  (((taxa T).image (fun x => (σ x).val)).sort (· ≤ ·))[0]?.getD 0

end WantedExt.Biology.OLAMeasureBoundWanted
