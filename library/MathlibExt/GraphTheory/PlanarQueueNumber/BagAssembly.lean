/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The argument for gluing child bags adapts the region decomposition in
`library/MathlibExt/Combinatorics/SimpleGraph/TreewidthDuality.lean` in this repository.
Copyright (c) Meta Platforms, Inc. and affiliates. Licensed under the repository LICENSE.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.TreewidthDuality

/-! # Gluing bounded rooted bag families at their boundary bag -/

namespace PlanarQueueNumber

open MetaMathlibExt.TreewidthDuality SimpleGraph Set

universe u

/-- **Rooted bags.** A finite rooted family of bags having size at most $k+1$ and connected
occurrences for each label. Labels may be absent; vertex and edge coverage are supplied for the
graph to be decomposed. -/
public structure RootBags (V : Type u) (k : ℕ) where
  /-- **Rooted tree.** The underlying finite rooted tree. -/
  tree : ParentTree.{u}
  /-- **Bags.** Vertex labels at each node. -/
  bag : tree.Node → Set V
  /-- **Bag size.** Uniform cardinality bound. -/
  size : ∀ t, (bag t).encard ≤ k + 1
  /-- **Highest occurrence.** Every occurrence ascends to a common top occurrence through nodes
  containing the label. -/
  ascend : ∀ v, ∃ top, ∀ t, v ∈ bag t → t ≠ top → t ≠ tree.root ∧ v ∈ bag (tree.parent t)

namespace RootBags

/-- **Single-bag family.** A single bag with no children. -/
public def leaf {V : Type u} {k : ℕ} (B : Set V) (hB : B.encard ≤ k + 1) : RootBags V k := {
  tree := {
    Node := PUnit
    root := PUnit.unit
    parent := id
    depth := fun _ => 0
    fixed := rfl
    down := fun t ht => (ht (Subsingleton.elim t _)).elim
  }
  bag := fun _ => B
  size := fun _ => hB
  ascend := fun _ => ⟨PUnit.unit,fun t _ ht => (ht (Subsingleton.elim t _)).elim⟩ }

/-- **Treewidth from rooted bags.** A rooted family covering the vertices and edges is a tree
decomposition of the same width. -/
public theorem realizes {V : Type u} {k : ℕ} (D : RootBags V k) (G : SimpleGraph V)
    (cover : ∀ v, ∃ t, v ∈ D.bag t) (edge : ∀ u v, G.Adj u v → ∃ t, u ∈ D.bag t ∧ v ∈ D.bag t) :
    G.HasTreewidthAtMost k := by
  classical
  refine ⟨{ ι := D.tree.Node, finite := D.tree.finite, T := D.tree.graph, isTree := D.tree.isTree,
            bag := D.bag, cover := cover, edge_mem := edge,
            coherent := D.tree.coherent D.bag D.ascend }, D.size⟩

private theorem parent_mem {V : Type u} {k : ℕ} (D : RootBags V k) {v : V} {t : D.tree.Node}
    (ht : v ∈ D.bag t) (hr : v ∈ D.bag D.tree.root) (hn : t ≠ D.tree.root) : v ∈ D.bag
      (D.tree.parent t) := by
  obtain ⟨s,hs⟩ := D.ascend v
  have he : D.tree.root = s := by by_contra h; exact (hs _ hr h).1 rfl
  exact (hs _ ht (he ▸ hn)).2

/-- **Gluing rooted bag families.** Attach the roots of a finite family of width-$k$ bag
families to a new root bag $B$ with at most $k+1$ labels. Any label of $B$ that occurs in a
child must occur at that child's root. A label outside $B$ may occur in at most one child.
The resulting family has exactly the new root bag and the child bags, with the same width bound. -/
public theorem glue {V I : Type u} [Finite I] {k : ℕ} (B : Set V) (hB : B.encard ≤ k + 1)
    (kids : I → RootBags V k)
    (attach : ∀ i v t, v ∈ B → v ∈ (kids i).bag t → v ∈ (kids i).bag (kids i).tree.root)
    (unique : ∀ i j v s t, v ∉ B → v ∈ (kids i).bag s → v ∈ (kids j).bag t → i = j) :
    ∃ D : RootBags V k, D.bag D.tree.root = B ∧
      (∀ i t, ∃ s, D.bag s = (kids i).bag t) ∧ (∀ s, D.bag s = B ∨ ∃ i t, D.bag s =
        (kids i).bag t) := by
  classical
  let F := branches fun i => (kids i).tree
  let bag : F.Node → Set V
    | none => B
    | some ⟨i,t⟩ => (kids i).bag t
  have occ (v : V) : ∃ top : F.Node, ∀ s, v ∈ bag s → s ≠ top → s ≠ F.root ∧ v ∈ bag (F.parent s) :=
    by
    by_cases hv : v ∈ B
    · refine ⟨none,?_⟩
      rintro (_ | ⟨i,t⟩) ht hn
      · exact (hn rfl).elim
      · refine ⟨Option.some_ne_none _,?_⟩
        by_cases hr : t = (kids i).tree.root
        · simpa [F,branches,bag,hr] using hv
        · simpa [F,branches,bag,hr] using (kids i).parent_mem ht (attach i v t hv ht) hr
    · by_cases appears : ∃ i t, v ∈ (kids i).bag t
      · obtain ⟨i,s,hs⟩ := appears
        obtain ⟨top,hTop⟩ := (kids i).ascend v
        refine ⟨some ⟨i,top⟩,?_⟩
        rintro (_ | ⟨j,t⟩) ht hn
        · exact (hv ht).elim
        · obtain rfl := unique i j v s t hv hs ht
          have neq : t ≠ top := fun eq => hn (eq ▸ rfl)
          obtain ⟨hr,hpar⟩ := hTop t ht neq
          exact ⟨Option.some_ne_none _, by simpa [F,branches,bag,hr] using hpar⟩
      · refine ⟨none,?_⟩
        rintro (_ | ⟨i,t⟩) ht _
        · exact (hv ht).elim
        · exact (appears ⟨i,t,ht⟩).elim
  refine ⟨⟨F,bag,?_,occ⟩,rfl,fun i t => ⟨some ⟨i,t⟩,rfl⟩,?_⟩
  · rintro (_ | ⟨i,t⟩)
    · exact hB
    · exact (kids i).size t
  · rintro (_ | ⟨i,t⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨i,t,rfl⟩

end RootBags
end PlanarQueueNumber
