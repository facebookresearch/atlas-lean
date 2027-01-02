/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.VertexIntegrity
public import Mathlib.Data.Finset.Basic

/-!
# Labeled rooted forests and the postorder sweep

Plant a new root above the roots of an arbitrary child forest. A disjoint union represents
siblings. For a fixed component-order cap, accumulate the surviving root components. At a
new root, either keep their union with that root or delete the root and record that same
oversized connected set. Sealed components never have to be merged again.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.TreeVertexIntegrity

open Finset SimpleGraph SimpleGraph.VertexIntegrity

/-- **Rooted forest on original labels.** `empty` has no vertices; `join` places two
forests side by side; `plant v F` makes every root of `F` a child of the new vertex `v`.
On a valid forest, one application of `plant` represents a tree of arbitrary degree.
The constructors themselves do not enforce distinct labels.

Source: representation used here for tree vertex integrity as defined by Drange et al.,
[§1, p. 2](https://arxiv.org/pdf/1403.6331v2#page=2). -/
inductive Forest (α : Type*) where
  | empty
  | join (left right : Forest α)
  | plant (label : α) (children : Forest α)
  deriving Repr

variable {α : Type*} [DecidableEq α]

namespace Forest

/-- **Vertex labels in a forest.** These are the finite ambient vertices for deletion.

Source: carrier representation here for Drange et al., [§1](https://arxiv.org/pdf/1403.6331v2#page=2). -/
def verts : Forest α → Finset α
  | .empty => ∅
  | .join A B => A.verts ∪ B.verts
  | .plant v F => insert v F.verts

/-- **Roots exposed to a future parent.** Planting above a forest leaves just the new
root exposed, irrespective of the number of children.

Source: boundary representation used here for Drange et al.,
[§1](https://arxiv.org/pdf/1403.6331v2#page=2). -/
def roots : Forest α → Finset α
  | .empty => ∅
  | .join A B => A.roots ∪ B.roots
  | .plant v _ => {v}

/-- **Unique vertex labels.** Sibling forests are disjoint and every planted vertex is
fresh. No extra labels are introduced when a component certificate is returned.

Source: well-formedness of the representation here for Drange et al.,
[§1](https://arxiv.org/pdf/1403.6331v2#page=2). -/
def Valid : Forest α → Prop
  | .empty => True
  | .join A B => A.Valid ∧ B.Valid ∧ Disjoint A.verts B.verts
  | .plant v F => F.Valid ∧ v ∉ F.verts

/-- **Original undirected graph.** On a valid forest a planted vertex is adjacent to each
child root, and joining forests adds no edges between them. Use the induced graph on `verts`
to ignore outside labels and on the surviving labels to take actual components after a deletion.

Source: induced-graph objective of Drange et al., [§1](https://arxiv.org/pdf/1403.6331v2#page=2);
the forest encoding is given here. -/
def graph : Forest α → SimpleGraph α
  | .empty => ⊥
  | .join A B => A.graph ⊔ B.graph
  | .plant v F => F.graph ⊔ SimpleGraph.fromRel (fun x y => x = v ∧ y ∈ F.roots)

/-- **Exposed roots are original vertices.**

Source: proved here for the forest encoding of Drange et al.,
[§1](https://arxiv.org/pdf/1403.6331v2#page=2). -/
theorem roots_sub (F : Forest α) : F.roots ⊆ F.verts := by
  induction F with
  | empty => exact Subset.rfl
  | join A B ia ib => exact union_subset_union ia ib
  | plant => exact singleton_subset_iff.mpr (mem_insert_self ..)

/-- **Edges have endpoints in the finite carrier.** This also applies to forests
before checking label uniqueness.

Source: proved here for the forest encoding of Drange et al.,
[§1](https://arxiv.org/pdf/1403.6331v2#page=2). -/
theorem endpoints (F : Forest α) {x y} (h : F.graph.Adj x y) : x ∈ F.verts ∧ y ∈ F.verts := by
  induction F with
  | empty => cases h
  | join A B ia ib =>
    rcases h with e | e
    · exact ⟨mem_union_left _ (ia e).1,mem_union_left _ (ia e).2⟩
    · exact ⟨mem_union_right _ (ib e).1,mem_union_right _ (ib e).2⟩
  | plant v F ih =>
    rcases h with e | ⟨_,⟨rfl,m⟩ | ⟨rfl,m⟩⟩
    · exact ⟨mem_insert_of_mem (ih e).1,mem_insert_of_mem (ih e).2⟩
    · exact ⟨mem_insert_self ..,mem_insert_of_mem (F.roots_sub m)⟩
    · exact ⟨mem_insert_of_mem (F.roots_sub m),mem_insert_self ..⟩

end Forest

/-- **Certificate from a single component-cap sweep.** Keep the deleted labels, the
survivors still attached to a forest root, and the vertex-disjoint oversized witnesses.
The active set may have several components before a parent joins them.

Source: certificate designed here for the component-order cap of Drange et al.,
[§1](https://arxiv.org/pdf/1403.6331v2#page=2). -/
structure Result (α : Type*) where
  /-- **Deleted original vertices.** One selected label per oversized witness.

Source: deletion set in Drange et al., [§1](https://arxiv.org/pdf/1403.6331v2#page=2). -/
  cut : Finset α
  /-- **Active survivors.** Union of surviving components incident to an exposed root.

Source: sweep invariant here for Drange et al., [§1](https://arxiv.org/pdf/1403.6331v2#page=2). -/
  active : Finset α
  /-- **Disjoint oversized connected sets.** Every deletion satisfying the cap must hit each.

Source: lower-bound certificate here for Drange et al., [§1](https://arxiv.org/pdf/1403.6331v2#page=2). -/
  pack : List (Finset α)

/-- **Postorder minimum-deletion sweep at a prescribed cap.** When planting a root,
combine it with the surviving child-root components. If this set is too large, bank it
and delete just its root. The certificate guarantees require `Forest.Valid`; repeated
labels in a raw decomposition are not checked or rejected by this function.

Source: sweep and packing proof given here for the cap objective of Drange et al.,
[§1, p. 2](https://arxiv.org/pdf/1403.6331v2#page=2). -/
def sweep (k : ℕ) : Forest α → Result α
  | .empty => ⟨∅,∅,[]⟩
  | .join A B =>
    let a := sweep k A; let b := sweep k B
    ⟨a.cut ∪ b.cut, a.active ∪ b.active, a.pack ++ b.pack⟩
  | .plant v F =>
    let a := sweep k F; let s := insert v a.active
    if k < s.card then ⟨insert v a.cut,∅,s::a.pack⟩ else ⟨a.cut,s,a.pack⟩

end Cslib.Algorithms.Lean.TreeVertexIntegrity
