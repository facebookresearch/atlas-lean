/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.TreewidthDuality
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-! # Breadth-first parents and vertical walks -/

namespace PlanarQueueNumber

open SimpleGraph

/-- **Breadth-first parents.** For each vertex other than the root, choose an adjacent vertex one
step closer to the root. -/
public structure BFSParents {V : Type*} (G : SimpleGraph V) (root : V) where
  /-- **Parent map.** The parent map fixes the root. -/
  parent : V → V
  /-- **Fixed root.** The root is its own parent. -/
  fixed : parent root = root
  /-- **Parent edge.** Every non-root vertex is adjacent to its parent. -/
  step : ∀ u, u ≠ root → G.Adj u (parent u)
  /-- **Distance drop.** Parent steps decrease distance to the root by exactly one. -/
  down : ∀ u, u ≠ root → G.dist (parent u) root + 1 = G.dist u root

/-- **Existence of breadth-first parents.** A connected graph admits breadth-first parents at any
specified root. -/
public theorem exists_bfsParents {V : Type*} {G : SimpleGraph V} (h : G.Connected) (r : V) :
    Nonempty (BFSParents G r) := by
  classical
  let parent u := if hu : u = r then r else (SimpleGraph.exists_parent h hu).choose
  refine ⟨⟨parent,by simp [parent],fun u hu => ?_,fun u hu => ?_⟩⟩
  · simpa [parent,hu] using (SimpleGraph.exists_parent h hu).choose_spec.1
  · simpa [parent, hu, SimpleGraph.dist_comm (u := r)] using
      (SimpleGraph.exists_parent h hu).choose_spec.2

namespace BFSParents

/-- **Parent-edge graph.** The undirected graph of breadth-first parent edges. -/
@[expose] public def tree {V : Type*} {G : SimpleGraph V} {r : V} (T : BFSParents G r) : SimpleGraph
    V :=
  fromRel (fun u v => T.parent u = v)

-- Every non-root vertex is adjacent to its parent in the parent-edge graph.
public theorem parent_adj {V : Type*} {G : SimpleGraph V} {r : V} (T : BFSParents G r)
    {u : V} (hu : u ≠ r) : T.tree.Adj u (T.parent u) := ⟨(T.step u hu).ne,Or.inl rfl⟩

/-- **Breadth-first spanning tree.** The graph of breadth-first parents is a spanning tree of a
finite graph. -/
public theorem tree_isTree {V : Type*} [Finite V] {G : SimpleGraph V} {r : V} (T : BFSParents G r) :
    T.tree.IsTree := by
  let F : MetaMathlibExt.TreewidthDuality.ParentTree :=
    { Node := V, root := r, parent := T.parent, depth := fun v => G.dist v r, fixed := T.fixed,
      down := fun v hv => by have h := T.down v hv; omega }
  exact F.isTree

/-- **Spanning subgraph.** Every tree edge is an edge of the graph used for breadth-first search.
-/
public theorem tree_le {V : Type*} {G : SimpleGraph V} {r : V} (T : BFSParents G r) : T.tree ≤ G :=
    by
  rintro u v ⟨hne,h | h⟩
  · have hu : u ≠ r := by rintro rfl; exact hne (T.fixed.symm.trans h)
    exact h ▸ T.step u hu
  · have hv : v ≠ r := by rintro rfl; exact hne.symm (T.fixed.symm.trans h)
    exact h ▸ (T.step v hv).symm

/-- **Upward walk.** Predicate on walks traveling only from child to parent. -/
@[expose] public def Up {V : Type*} {G : SimpleGraph V} {r : V} (T : BFSParents G r) :
    ∀ {a b : V}, G.Walk a b → Prop
  | _, _, .nil => True
  | a, _, .cons (v := v) _ p => T.parent a = v ∧ Up T p

/-- **Length of an ascent.** Along an upward walk, length equals the drop in breadth-first layer.
-/
public theorem up_length {V : Type*} {G : SimpleGraph V} {r a b : V} (T : BFSParents G r)
    {p : G.Walk a b} (h : T.Up p) : p.length + G.dist b r = G.dist a r := by
  induction p with
  | nil => simp
  | @cons u v w e p ih =>
    obtain ⟨hv,ht⟩ := h
    have hu : u ≠ r := by rintro rfl; exact e.ne (T.fixed.symm.trans hv)
    have hh := hv ▸ T.down u hu
    rw [Walk.length_cons]; have hlen := ih ht; omega

-- Each vertex of an upward walk is at most as far from the root as its starting vertex.
public theorem up_dist_le {V : Type*} {G : SimpleGraph V} {r a b : V} (T : BFSParents G r)
    {p : G.Walk a b} (h : T.Up p) {x : V} (hx : x ∈ p.support) : G.dist x r ≤ G.dist a r := by
  induction p with
  | nil => rw [Walk.mem_support_nil_iff.mp hx]
  | @cons u v w e p ih =>
    obtain ⟨hv,ht⟩ := h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_rfl
    · have hu : u ≠ r := by rintro rfl; exact e.ne (T.fixed.symm.trans hv)
      have hh := hv ▸ T.down u hu
      have hnext := ih ht hx
      omega

/-- **One vertex per layer.** An upward walk meets each distance layer in at most one vertex. -/
public theorem up_pairwise {V : Type*} {G : SimpleGraph V} {r a b : V} (T : BFSParents G r)
    {p : G.Walk a b} (h : T.Up p) : p.support.Pairwise (fun x y => G.dist y r < G.dist x r) := by
  induction p with
  | nil => simp
  | @cons u v w e p ih =>
    obtain ⟨hv,ht⟩ := h
    have hu : u ≠ r := by rintro rfl; exact e.ne (T.fixed.symm.trans hv)
    have hh := hv ▸ T.down u hu
    apply List.pairwise_cons.mpr
    exact ⟨fun x hx => by have hnext := T.up_dist_le ht hx; omega,ih ht⟩

/-- **Simplicity of upward walks.** Upward walks never repeat a vertex. -/
public theorem up_isPath {V : Type*} {G : SimpleGraph V} {r a b : V} (T : BFSParents G r)
    {p : G.Walk a b} (h : T.Up p) : p.IsPath := by
  apply p.isPath_def.mpr
  change p.support.Pairwise (fun x y => x ≠ y)
  apply List.Pairwise.imp _ (T.up_pairwise h)
  rintro x y he rfl
  exact (lt_irrefl _ he)

end BFSParents
end PlanarQueueNumber
