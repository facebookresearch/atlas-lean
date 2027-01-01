/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Dedup

/-!
# Routes and cuts of a labeled, edge-weighted tree

Root a tree at its departure vertex. In a valid tree a graft joins two disjoint rooted trees by one
edge between their roots; the first root remains the root. This allows arbitrary branching:
attach further children by further grafts at the same root. All vertex identifiers in a
route that starts at a vertex of the tree are original labels. A route may return along an edge
any number of times.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.TreeOrienteering

/-- **Rooted edge decomposition.** A single vertex carries its original label. Grafting
joins the two roots by an undirected edge of the given natural length, possibly zero.

Source: tree model given here for walk orienteering as defined by Buchin et al.,
[§1, p. 2](https://arxiv.org/pdf/2410.12401v1#page=2). -/
inductive Tree where
  | tip (label : ℕ)
  | graft (left : Tree) (length : ℕ) (right : Tree)
  deriving Repr, DecidableEq

namespace Tree

/-- **Starting vertex of a rooted tree.** A graft keeps the root of the first tree.

Source: chosen here for the fixed-start walk objective of Buchin et al.,
[§1](https://arxiv.org/pdf/2410.12401v1#page=2). -/
def root : Tree → ℕ
  | .tip v => v
  | .graft A _ _ => A.root

/-- **Original vertex labels.** The two children of a valid graft have disjoint supports.

Source: the labeled representation used here for Buchin et al.,
[§1](https://arxiv.org/pdf/2410.12401v1#page=2). -/
def verts : Tree → Finset ℕ
  | .tip v => {v}
  | .graft A _ B => A.verts ∪ B.verts

/-- **Distinct original vertices.** Each graft really joins two disjoint trees, so its
root-to-root edge is a bridge and labels never identify different vertices.

Source: well-formedness for the representation here; cf. Buchin et al.,
[§1](https://arxiv.org/pdf/2410.12401v1#page=2). -/
def Valid : Tree → Prop
  | .tip _ => True
  | .graft A _ B => A.Valid ∧ B.Valid ∧ Disjoint A.verts B.verts

/-- **The starting vertex belongs to the tree.**

Source: proved here for the representation of the walk problem of Buchin et al.,
[§1](https://arxiv.org/pdf/2410.12401v1#page=2). -/
theorem root_mem (T : Tree) : T.root ∈ T.verts := by
  induction T with
  | tip => simp [root,verts]
  | graft A w B h _ => exact Finset.mem_union_left _ h

/-- **Original undirected edge with its length.** There are no shortcuts: a step is
inside one child tree or traverses the graft edge in one of its two directions.

Source: original graph walks as in Buchin et al., [§1](https://arxiv.org/pdf/2410.12401v1#page=2);
the graft encoding is given here. -/
def Step : Tree → ℕ → ℕ → ℕ → Prop
  | .tip _, _, _, _ => False
  | .graft A w B, x, c, y => A.Step x c y ∨ B.Step x c y ∨
    c = w ∧ (x = A.root ∧ y = B.root ∨ x = B.root ∧ y = A.root)

/-- **Route on original edges.** Starting at `x`, follow the listed subsequent vertices
and finish at `y`. The last index is the sum of lengths of traversals, with multiplicity.
An empty list means staying at its start, not a missing solution. The start may be any number:
from a label outside the tree only this empty route exists.

Source: Buchin et al., [§1, p. 2](https://arxiv.org/pdf/2410.12401v1#page=2), for
walk costs; we prescribe the terminal vertex as well. -/
inductive Route (T : Tree) : ℕ → List ℕ → ℕ → ℕ → Prop where
  | stay (x) : Route T x [] x 0
  | move {x y z d c l} : T.Step x d y → Route T y l z c → Route T x (y::l) z (d+c)

/-- **Concatenation adds travel lengths.** The intermediate vertex is not omitted from
travel, nor charged a second prize merely because it is the junction.

Source: elementary walk concatenation for Buchin et al.,
[§1](https://arxiv.org/pdf/2410.12401v1#page=2); proved here. -/
theorem Route.append {T : Tree} {x y z l r c d} (h : T.Route x l y c) (j : T.Route y r z d) :
    T.Route x (l ++ r) z (c+d) := by
  induction h with
  | stay => simpa using j
  | move e _ ih => simpa [Nat.add_assoc] using Route.move e (ih j)

/-- **Every step has both endpoints in its tree.**

Source: proved here for original-edge walks as in Buchin et al.,
[§1](https://arxiv.org/pdf/2410.12401v1#page=2). -/
theorem Step.mem {T : Tree} {x d y} (h : T.Step x d y) : x ∈ T.verts ∧ y ∈ T.verts := by
  induction T with
  | tip => cases h
  | graft A w B ha hb =>
    rcases h with e | e | ⟨_,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact ⟨Finset.mem_union_left _ (ha e).1,Finset.mem_union_left _ (ha e).2⟩
    · exact ⟨Finset.mem_union_right _ (hb e).1,Finset.mem_union_right _ (hb e).2⟩
    · exact ⟨Finset.mem_union_left _ A.root_mem,Finset.mem_union_right _ B.root_mem⟩
    · exact ⟨Finset.mem_union_right _ B.root_mem,Finset.mem_union_left _ A.root_mem⟩

/-- **Original vertices visited.** Count the start once and suppress all repetitions
before adding prizes, even if an edge has zero cost.

Source: Buchin et al., [§1, p. 2](https://arxiv.org/pdf/2410.12401v1#page=2),
for collecting a visited vertex's prize only once. -/
def seen (x : ℕ) (l : List ℕ) : Finset ℕ := insert x l.toFinset

/-- **A route starting at a vertex of its tree stays in the tree and visits its terminal.**

Source: proved here for the original walks of Buchin et al.,
[§1](https://arxiv.org/pdf/2410.12401v1#page=2). -/
theorem Route.support {T : Tree} {x y l c} (h : T.Route x l y c) (hx : x ∈ T.verts) :
    seen x l ⊆ T.verts ∧ y ∈ seen x l := by
  induction h with
  | stay => simpa [seen] using hx
  | move e _ ih =>
    obtain ⟨sub,mem⟩ := ih e.mem.2
    simp only [seen,List.toFinset_cons] at sub mem ⊢
    exact ⟨Finset.insert_subset hx sub,Finset.mem_insert_of_mem mem⟩

end Tree

end Cslib.Algorithms.Lean.TreeOrienteering
