/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import MathlibExt.Combinatorics.SimpleGraph.EdgeIndexedMultigraph
public import MathlibExt.ComputerScience.TJoinDominant

/-!
# The weighted tree augmentation problem

A graph with links (`GraphWithLinks`) is a simple graph on a vertex type together with a finite set
of links, which are unordered pairs of distinct vertices. A tree with links (`TreeWithLinks`) is
one whose graph is a tree, and an instance of the weighted tree augmentation problem (`Instance`)
adds a real weight to each link. A link covers the edges of the paths joining its endpoints, which
in a tree form the unique tree path (`GraphWithLinks.pathEdges`). A set of links is feasible when
its links cover every edge (`GraphWithLinks.IsFeasible`), and the problem asks for a feasible set of
least total weight (`Instance.IsOptimal`). `GraphWithLinks.IsCutLPFeasible` gives the feasible
region of the natural cut LP. These definitions do not require the graph to be a tree, the vertex
type to be finite or the weights to be positive.

`SimpleGraph.EdgeIndexedMultigraph.IsTwoEdgeConnected` reads 2-edge-connectivity of an
edge-indexed multigraph through indexed walks avoiding each edge.
`TreeWithLinks.isFeasible_iff_augmentedTwoEdgeConnected` shows that, for a tree, a set of links is
feasible exactly when the multigraph of the tree edges and its links, kept as distinct edges
(`GraphWithLinks.augmented`), is 2-edge-connected (`GraphWithLinks.AugmentedTwoEdgeConnected`), and
`Instance.isOptimal_iff_augmentedTwoEdgeConnected` shows that the optimal sets are then the
least-weight sets of links with this property.
-/

public section

namespace SimpleGraph.EdgeIndexedMultigraph

/-- **Two-edge-connected multigraphs.** An edge-indexed multigraph $M$ with vertex type $V$ and
edge type $E$ is 2-edge-connected when any two vertices are joined by an indexed walk in $M$ and,
for every edge $f \in E$, any two vertices are joined by an indexed walk in $M$ that does not
traverse $f$. This reading of 2-edge-connectivity, through indexed walks of the multigraph avoiding
each edge, is introduced here.

Source: as defined on the repository page
[Weighted tree augmentation problem (WTAP)](https://github.com/facebookresearch/atlas-lean/blob/c9d567d5bb8fe078e5c2518fac2f20294e517544/graph/roadmap/ComputerScience/approximation-algorithms/primal-dual-method-for-constrained-forests/tree-and-connectivity-augmentation/weighted-tree-augmentation.md),
which gives no full reference for its first source and credits Greg N. Frederickson and Joseph
JaJa, *Approximation Algorithms for Several Graph Augmentation Problems*, SIAM Journal on
Computing (1981) (not read; unverified), and [Vera Traub and Rico Zenklusen, *A Better-Than-2
Approximation for Weighted Tree Augmentation* (arXiv:2104.07114)][traub2021better] (not read;
unverified). -/
def IsTwoEdgeConnected {V E : Type*} (M : EdgeIndexedMultigraph V E) : Prop :=
  (∀ u v : V, Nonempty (M.IndexedWalk u v)) ∧
    ∀ (f : E) (u v : V), ∃ p : M.IndexedWalk u v, f ∉ p.edges

theorem isTwoEdgeConnected_iff {V E : Type*} (M : EdgeIndexedMultigraph V E) :
    M.IsTwoEdgeConnected ↔ (∀ u v : V, Nonempty (M.IndexedWalk u v)) ∧
      ∀ (f : E) (u v : V), ∃ p : M.IndexedWalk u v, f ∉ p.edges := by
  rw [IsTwoEdgeConnected]

end SimpleGraph.EdgeIndexedMultigraph

namespace Cslib.Algorithms.Lean.Approximation.WeightedTreeAugmentation

open SimpleGraph MathlibExt.Combinatorics.Optimization

/-- **A graph with links.** On a vertex type $V$, a graph with links consists of a simple graph
$G = (V, E)$ and a finite set $L$ of links, which are unordered pairs $\{u, v\}$ of distinct
vertices. In the weighted tree augmentation problem $G$ is a spanning tree, a tree whose vertex set
is all of $V$; the definition does not require $G$ to be a tree or $V$ to be finite.

Source: as defined on the repository page
[Weighted tree augmentation problem (WTAP)](https://github.com/facebookresearch/atlas-lean/blob/c9d567d5bb8fe078e5c2518fac2f20294e517544/graph/roadmap/ComputerScience/approximation-algorithms/primal-dual-method-for-constrained-forests/tree-and-connectivity-augmentation/weighted-tree-augmentation.md),
which gives no full reference for its first source and credits Greg N. Frederickson and Joseph
JaJa, *Approximation Algorithms for Several Graph Augmentation Problems*, SIAM Journal on
Computing (1981) (not read; unverified), and [Vera Traub and Rico Zenklusen, *A Better-Than-2
Approximation for Weighted Tree Augmentation* (arXiv:2104.07114)][traub2021better] (not read;
unverified). -/
structure GraphWithLinks (V : Type*) where
  /-- The graph $G$. -/
  graph : SimpleGraph V
  /-- The set $L$ of links. -/
  links : Finset (Sym2 V)
  /-- Every link joins two distinct vertices. -/
  not_isDiag : ∀ ℓ ∈ links, ¬ℓ.IsDiag

/-- **A spanning tree with links.** On a vertex type $V$, a tree with links is a graph with links,
a simple graph $G = (V, E)$ with a finite set $L$ of links, which are unordered pairs $\{u, v\}$
of distinct vertices, whose graph $G$ is a tree; $G$ is then a spanning tree, a tree whose vertex
set is all of $V$. The definition does not require $V$ to be finite.

Source: as defined on the repository page
[Weighted tree augmentation problem (WTAP)](https://github.com/facebookresearch/atlas-lean/blob/c9d567d5bb8fe078e5c2518fac2f20294e517544/graph/roadmap/ComputerScience/approximation-algorithms/primal-dual-method-for-constrained-forests/tree-and-connectivity-augmentation/weighted-tree-augmentation.md),
which gives no full reference for its first source and credits Greg N. Frederickson and Joseph
JaJa, *Approximation Algorithms for Several Graph Augmentation Problems*, SIAM Journal on
Computing (1981) (not read; unverified), and [Vera Traub and Rico Zenklusen, *A Better-Than-2
Approximation for Weighted Tree Augmentation* (arXiv:2104.07114)][traub2021better] (not read;
unverified). -/
structure TreeWithLinks (V : Type*) extends GraphWithLinks V where
  /-- The graph $G$ is a tree. -/
  isTree : graph.IsTree

namespace GraphWithLinks

variable {V : Type*} (G : GraphWithLinks V)

/-- **Path edges of a pair of vertices.** For a simple graph $G = (V, E)$ with links $L$ and an
unordered pair $\ell = \{u, v\}$ of vertices, $P_\ell \subseteq E$ is the set of the edges of
paths from $u$ to $v$ in $G$; when $G$ is a tree there is exactly one such path, so $P_\ell$ is its
edge set. A link $\ell$ covers the edges in $P_\ell$. The definition does not require $G$ to be a
tree or $\ell$ to be a link.

Source: as defined on the repository page
[Weighted tree augmentation problem (WTAP)](https://github.com/facebookresearch/atlas-lean/blob/c9d567d5bb8fe078e5c2518fac2f20294e517544/graph/roadmap/ComputerScience/approximation-algorithms/primal-dual-method-for-constrained-forests/tree-and-connectivity-augmentation/weighted-tree-augmentation.md),
which gives no full reference for its first source and credits Greg N. Frederickson and Joseph
JaJa, *Approximation Algorithms for Several Graph Augmentation Problems*, SIAM Journal on
Computing (1981) (not read; unverified), and [Vera Traub and Rico Zenklusen, *A Better-Than-2
Approximation for Weighted Tree Augmentation* (arXiv:2104.07114)][traub2021better] (not read;
unverified). -/
def pathEdges (ℓ : Sym2 V) : Set (Sym2 V) :=
  {e | ∃ u v, ℓ = s(u, v) ∧ ∃ p : G.graph.Walk u v, p.IsPath ∧ e ∈ p.edges}

/-- **Feasible sets of links.** For a simple graph $G = (V, E)$ with links $L$, a set
$F \subseteq L$ of links is feasible when its links cover every edge, that is,
$\bigcup_{\ell \in F} P_\ell = E$, where $P_\ell$ is the set of the edges of paths in $G$ joining
the endpoints of $\ell$, the edge set of the unique such path when $G$ is a tree. The definition
does not require $G$ to be a tree.

Source: as defined on the repository page
[Weighted tree augmentation problem (WTAP)](https://github.com/facebookresearch/atlas-lean/blob/c9d567d5bb8fe078e5c2518fac2f20294e517544/graph/roadmap/ComputerScience/approximation-algorithms/primal-dual-method-for-constrained-forests/tree-and-connectivity-augmentation/weighted-tree-augmentation.md),
which gives no full reference for its first source and credits Greg N. Frederickson and Joseph
JaJa, *Approximation Algorithms for Several Graph Augmentation Problems*, SIAM Journal on
Computing (1981) (not read; unverified), and [Vera Traub and Rico Zenklusen, *A Better-Than-2
Approximation for Weighted Tree Augmentation* (arXiv:2104.07114)][traub2021better] (not read;
unverified). -/
def IsFeasible (F : Finset G.links) : Prop :=
  ⋃ ℓ ∈ F, G.pathEdges ℓ = G.graph.edgeSet

/-- The links of a set of links, as an edge-indexed multigraph. -/
private def linkMultigraph (F : Finset G.links) : EdgeIndexedMultigraph V F where
  ends ℓ := ℓ.1.1
  loopless ℓ v h := by
    have h' : (ℓ.1 : Sym2 V) = s(v, v) := h
    exact G.not_isDiag ℓ.1.1 ℓ.1.2 (by rw [h']; exact Sym2.mk_isDiag_iff.mpr rfl)

/-- **Graph edges and links as one multigraph.** For a simple graph $G = (V, E)$ with links $L$
and a set $F \subseteq L$ of links, the multigraph $(V, E \uplus F)$ is the edge-indexed
multigraph on $V$ whose edges are the edges of $G$ and the links of $F$, each with its own
endpoints: the disjoint sum of $G$, viewed as a multigraph, and the multigraph of the links of
$F$. Edges of $G$ and links keep distinct identities, so a link with the same endpoints as an edge
of $G$ is a second, parallel edge. The definition does not require $G$ to be a tree.

Source: as defined on the repository page
[Weighted tree augmentation problem (WTAP)](https://github.com/facebookresearch/atlas-lean/blob/c9d567d5bb8fe078e5c2518fac2f20294e517544/graph/roadmap/ComputerScience/approximation-algorithms/primal-dual-method-for-constrained-forests/tree-and-connectivity-augmentation/weighted-tree-augmentation.md),
which gives no full reference for its first source and credits Greg N. Frederickson and Joseph
JaJa, *Approximation Algorithms for Several Graph Augmentation Problems*, SIAM Journal on
Computing (1981) (not read; unverified), and [Vera Traub and Rico Zenklusen, *A Better-Than-2
Approximation for Weighted Tree Augmentation* (arXiv:2104.07114)][traub2021better] (not read;
unverified). -/
def augmented (F : Finset G.links) : EdgeIndexedMultigraph V (G.graph.edgeSet ⊕ F) :=
  (TJoin.simpleGraphAsMultigraph G.graph).disjointSum (G.linkMultigraph F)

/-- **Two-edge-connectivity of a graph augmented by links.** For a simple graph $G = (V, E)$ with
links $L$ and a set $F \subseteq L$ of links, the multigraph $(V, E \uplus F)$ of the edges of $G$
and the links of $F$, kept as distinct edges, is 2-edge-connected when any two vertices are joined
by a walk in it and, for every edge $f$ of it, by a walk in it that does not traverse $f$. This
reading of 2-edge-connectivity, through indexed walks of the multigraph avoiding each edge, is
introduced here. The definition does not require $G$ to be a tree.

Source: as defined on the repository page
[Weighted tree augmentation problem (WTAP)](https://github.com/facebookresearch/atlas-lean/blob/c9d567d5bb8fe078e5c2518fac2f20294e517544/graph/roadmap/ComputerScience/approximation-algorithms/primal-dual-method-for-constrained-forests/tree-and-connectivity-augmentation/weighted-tree-augmentation.md),
which gives no full reference for its first source and credits Greg N. Frederickson and Joseph
JaJa, *Approximation Algorithms for Several Graph Augmentation Problems*, SIAM Journal on
Computing (1981) (not read; unverified), and [Vera Traub and Rico Zenklusen, *A Better-Than-2
Approximation for Weighted Tree Augmentation* (arXiv:2104.07114)][traub2021better] (not read;
unverified). -/
def AugmentedTwoEdgeConnected (F : Finset G.links) : Prop :=
  (G.augmented F).IsTwoEdgeConnected

open Classical in
/-- **The cut LP of tree augmentation.** For a simple graph $G = (V, E)$ with links $L$, the
natural cut LP replaces a set $F \subseteq L$ of links by a vector $y \in \mathbb{R}^L$; such a
vector is feasible for it when $y_\ell \ge 0$ for every link $\ell$ and
$\sum_{\ell \in L,\ e \in P_\ell} y_\ell \ge 1$ for every edge $e \in E$, where $P_\ell$ is the set
of the edges of paths in $G$ joining the endpoints of $\ell$. This reading of the page's LP
relaxation as its feasible region is introduced here. The definition does not require $G$ to be a
tree.

Source: as defined on the repository page
[Weighted tree augmentation problem (WTAP)](https://github.com/facebookresearch/atlas-lean/blob/c9d567d5bb8fe078e5c2518fac2f20294e517544/graph/roadmap/ComputerScience/approximation-algorithms/primal-dual-method-for-constrained-forests/tree-and-connectivity-augmentation/weighted-tree-augmentation.md),
which gives no full reference for its first source and credits Greg N. Frederickson and Joseph
JaJa, *Approximation Algorithms for Several Graph Augmentation Problems*, SIAM Journal on
Computing (1981) (not read; unverified), and [Vera Traub and Rico Zenklusen, *A Better-Than-2
Approximation for Weighted Tree Augmentation* (arXiv:2104.07114)][traub2021better] (not read;
unverified). -/
def IsCutLPFeasible (y : G.links → ℝ) : Prop :=
  (∀ ℓ, 0 ≤ y ℓ) ∧
    ∀ e ∈ G.graph.edgeSet, 1 ≤ ∑ ℓ ∈ Finset.univ.filter (fun ℓ : G.links ↦ e ∈ G.pathEdges ℓ), y ℓ

theorem mem_pathEdges (ℓ e : Sym2 V) :
    e ∈ G.pathEdges ℓ ↔ ∃ u v, ℓ = s(u, v) ∧ ∃ p : G.graph.Walk u v, p.IsPath ∧ e ∈ p.edges := by
  rw [pathEdges]
  exact Iff.rfl

theorem pathEdges_subset (ℓ : Sym2 V) : G.pathEdges ℓ ⊆ G.graph.edgeSet := by
  rintro e ⟨u, v, -, p, -, he⟩
  exact p.edges_subset_edgeSet he

theorem augmented_ends_inl (F : Finset G.links) (e : G.graph.edgeSet) :
    (G.augmented F).ends (.inl e) = e := by
  rw [augmented, EdgeIndexedMultigraph.disjointSum_ends_inl]
  rfl

theorem augmented_ends_inr (F : Finset G.links) (ℓ : F) :
    (G.augmented F).ends (.inr ℓ) = ℓ.1 := by
  rw [augmented, EdgeIndexedMultigraph.disjointSum_ends_inr]
  rfl

theorem augmentedTwoEdgeConnected_iff (F : Finset G.links) :
    G.AugmentedTwoEdgeConnected F ↔ (G.augmented F).IsTwoEdgeConnected := by
  rw [AugmentedTwoEdgeConnected]

open Classical in
theorem isCutLPFeasible_iff (y : G.links → ℝ) :
    G.IsCutLPFeasible y ↔ (∀ ℓ, 0 ≤ y ℓ) ∧
      ∀ e ∈ G.graph.edgeSet,
        1 ≤ ∑ ℓ ∈ Finset.univ.filter (fun ℓ : G.links ↦ e ∈ G.pathEdges ℓ), y ℓ := by
  rw [IsCutLPFeasible]

theorem isFeasible_iff (F : Finset G.links) :
    G.IsFeasible F ↔ ∀ e ∈ G.graph.edgeSet, ∃ ℓ ∈ F, e ∈ G.pathEdges ℓ := by
  rw [IsFeasible]
  constructor
  · intro h e he
    rw [← h] at he
    obtain ⟨ℓ, hℓ, he⟩ := Set.mem_iUnion₂.mp he
    exact ⟨ℓ, hℓ, he⟩
  · intro h
    refine Set.Subset.antisymm (Set.iUnion₂_subset fun ℓ _ ↦ G.pathEdges_subset ℓ) ?_
    intro e he
    obtain ⟨ℓ, hℓ, he⟩ := h e he
    exact Set.mem_iUnion₂.mpr ⟨ℓ, hℓ, he⟩

/-! ### Walks in the augmented multigraph -/

/-- Concatenation of indexed walks. -/
private def iappend {E : Type*} {M : EdgeIndexedMultigraph V E} :
    ∀ {u v w : V}, M.IndexedWalk u v → M.IndexedWalk v w → M.IndexedWalk u w
  | _, _, _, .nil _, q => q
  | _, _, _, .cons e he p, q => .cons e he (iappend p q)

private theorem mem_edges_iappend {E : Type*} {M : EdgeIndexedMultigraph V E} {u v w : V}
    (p : M.IndexedWalk u v) (q : M.IndexedWalk v w) (f : E) :
    f ∈ (iappend p q).edges ↔ f ∈ p.edges ∨ f ∈ q.edges := by
  induction p with
  | nil => simp [iappend]
  | cons e he p ih => simp [iappend, ih, or_assoc]

/-- A walk in the graph, as an indexed walk through graph edges of the augmented multigraph. -/
private def liftWalk (F : Finset G.links) :
    ∀ {u v : V}, G.graph.Walk u v → (G.augmented F).IndexedWalk u v
  | _, _, .nil => .nil _
  | _, _, .cons h p =>
    .cons (.inl ⟨_, G.graph.mem_edgeSet.mpr h⟩) (G.augmented_ends_inl F _) (liftWalk F p)

private theorem mem_edges_liftWalk (F : Finset G.links) {u v : V} (p : G.graph.Walk u v)
    {f : G.graph.edgeSet ⊕ F} (hf : f ∈ (G.liftWalk F p).edges) :
    ∃ e : G.graph.edgeSet, f = .inl e ∧ (e : Sym2 V) ∈ p.edges := by
  induction p with
  | nil => simp [liftWalk] at hf
  | cons h p ih =>
    have hcons : (G.liftWalk F (.cons h p)).edges =
        .inl ⟨_, G.graph.mem_edgeSet.mpr h⟩ :: (G.liftWalk F p).edges := rfl
    rw [hcons, List.mem_cons] at hf
    rcases hf with rfl | hf
    · exact ⟨_, rfl, by simp⟩
    · obtain ⟨e, rfl, he⟩ := ih hf
      exact ⟨e, rfl, by simp [he]⟩

/-- Joined by a walk of the augmented multigraph that does not traverse the edge `f`. -/
private def Avoids (F : Finset G.links) (f : G.graph.edgeSet ⊕ F) (u v : V) : Prop :=
  ∃ p : (G.augmented F).IndexedWalk u v, f ∉ p.edges

omit G in
private theorem Avoids.trans {G : GraphWithLinks V} {F : Finset G.links}
    {f : G.graph.edgeSet ⊕ F} {u v w : V} (h₁ : G.Avoids F f u v) (h₂ : G.Avoids F f v w) :
    G.Avoids F f u w := by
  obtain ⟨p, hp⟩ := h₁
  obtain ⟨q, hq⟩ := h₂
  exact ⟨iappend p q, by rw [mem_edges_iappend]; tauto⟩

/-- A walk avoiding a graph edge gives a walk of the augmented multigraph avoiding it. -/
private theorem avoids_of_reachable {F : Finset G.links} {a b : V} (hab : G.graph.Adj a b)
    {u v : V} (h : (G.graph.deleteEdges {s(a, b)}).Reachable u v) :
    G.Avoids F (.inl ⟨s(a, b), G.graph.mem_edgeSet.mpr hab⟩) u v := by
  obtain ⟨p, hp⟩ := reachable_deleteEdges_iff_exists_walk.mp h
  refine ⟨G.liftWalk F p, fun hf ↦ ?_⟩
  obtain ⟨e, he, hep⟩ := G.mem_edges_liftWalk F p hf
  cases he
  exact hp hep

/-- The link step of a covering link, in either direction. -/
private theorem avoids_link {F : Finset G.links} (e : G.graph.edgeSet) (ℓ : F) {x y : V}
    (hℓ : (ℓ.1 : Sym2 V) = s(x, y)) :
    G.Avoids F (.inl e) x y ∧ G.Avoids F (.inl e) y x := by
  have hxy : (G.augmented F).ends (.inr ℓ) = s(x, y) := (G.augmented_ends_inr F ℓ).trans hℓ
  have hyx : (G.augmented F).ends (.inr ℓ) = s(y, x) := hxy.trans Sym2.eq_swap
  refine ⟨⟨.cons (.inr ℓ) hxy (.nil _), ?_⟩, ⟨.cons (.inr ℓ) hyx (.nil _), ?_⟩⟩ <;> simp

/-! ### Tree edges as bridges -/

/-- After deleting an edge of a tree, every vertex is reachable from one of its endpoints. -/
private theorem reachable_or_reachable (hT : G.graph.IsTree) {a b : V} (z : V) :
    (G.graph.deleteEdges {s(a, b)}).Reachable a z ∨
      (G.graph.deleteEdges {s(a, b)}).Reachable b z := by
  obtain ⟨p⟩ := hT.connected.preconnected a z
  suffices key : ∀ {w z : V} (_ : G.graph.Walk w z),
      ((G.graph.deleteEdges {s(a, b)}).Reachable a w ∨
        (G.graph.deleteEdges {s(a, b)}).Reachable b w) →
      ((G.graph.deleteEdges {s(a, b)}).Reachable a z ∨
        (G.graph.deleteEdges {s(a, b)}).Reachable b z) from
    key p (Or.inl (Reachable.refl a))
  intro w z q
  induction q with
  | nil => exact id
  | @cons x y z hxy q ih =>
    intro hx
    apply ih
    by_cases hxe : s(x, y) = s(a, b)
    · rcases Sym2.eq_iff.mp hxe with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact Or.inr (Reachable.refl _)
      · exact Or.inl (Reachable.refl _)
    · have hadj : (G.graph.deleteEdges {s(a, b)}).Adj x y :=
        deleteEdges_adj.mpr ⟨hxy, by simpa using hxe⟩
      exact hx.imp (fun h ↦ h.trans hadj.reachable) (fun h ↦ h.trans hadj.reachable)

/-- The endpoints of a tree path through a tree edge are separated by deleting that edge. -/
private theorem not_reachable_of_mem_edges (hT : G.graph.IsTree) {a b x y : V}
    (p : G.graph.Walk x y) (hp : p.IsPath) (he : s(a, b) ∈ p.edges) :
    ¬(G.graph.deleteEdges {s(a, b)}).Reachable x y := by
  classical
  rw [reachable_deleteEdges_iff_exists_walk]
  rintro ⟨q, hq⟩
  have heq : q.bypass = p := (hT.existsUnique_path x y).unique q.bypass_isPath hp
  exact hq (q.edges_bypass_subset_edges (heq ▸ he))

/-! ### The equivalence -/

/-- A covered tree edge has a detour through its covering link, in either direction. -/
private theorem avoids_of_covered (hT : G.graph.IsTree) {F : Finset G.links} {a b : V}
    (hab : G.graph.Adj a b) (hcov : ∃ ℓ ∈ F, s(a, b) ∈ G.pathEdges ℓ) :
    G.Avoids F (.inl ⟨s(a, b), G.graph.mem_edgeSet.mpr hab⟩) a b ∧
      G.Avoids F (.inl ⟨s(a, b), G.graph.mem_edgeSet.mpr hab⟩) b a := by
  obtain ⟨ℓ, hℓF, x, y, hℓ, P, hP, heP⟩ := hcov
  have hsep := G.not_reachable_of_mem_edges hT P hP heP
  have hlink := G.avoids_link (F := F) ⟨s(a, b), G.graph.mem_edgeSet.mpr hab⟩ ⟨ℓ, hℓF⟩ hℓ
  rcases G.reachable_or_reachable hT (a := a) (b := b) x with hx | hx <;>
    rcases G.reachable_or_reachable hT (a := a) (b := b) y with hy | hy
  · exact absurd (hx.symm.trans hy) hsep
  · exact ⟨(G.avoids_of_reachable hab hx).trans
        (hlink.1.trans (G.avoids_of_reachable hab hy.symm)),
      (G.avoids_of_reachable hab hy).trans (hlink.2.trans (G.avoids_of_reachable hab hx.symm))⟩
  · exact ⟨(G.avoids_of_reachable hab hy).trans
        (hlink.2.trans (G.avoids_of_reachable hab hx.symm)),
      (G.avoids_of_reachable hab hx).trans (hlink.1.trans (G.avoids_of_reachable hab hy.symm))⟩
  · exact absurd (hx.symm.trans hy) hsep

/-- A walk avoiding a tree edge from one side of it to the other crosses through a covering
link. -/
private theorem covered_of_avoids (hT : G.graph.IsTree) {F : Finset G.links} {a b : V}
    (hab : G.graph.Adj a b) :
    ∀ {w z : V} (p : (G.augmented F).IndexedWalk w z),
      .inl ⟨s(a, b), G.graph.mem_edgeSet.mpr hab⟩ ∉ p.edges →
      (G.graph.deleteEdges {s(a, b)}).Reachable a w →
      ¬(G.graph.deleteEdges {s(a, b)}).Reachable a z → ∃ ℓ ∈ F, s(a, b) ∈ G.pathEdges ℓ := by
  intro w z p
  induction p with
  | nil v => exact fun _ hw hz ↦ absurd hw hz
  | @cons x y z g hg p ih =>
    intro hnot hx hz
    simp only [EdgeIndexedMultigraph.IndexedWalk.edges_cons, List.mem_cons, not_or] at hnot
    by_cases hy : (G.graph.deleteEdges {s(a, b)}).Reachable a y
    · exact ih hnot.2 hy hz
    rcases g with g | ℓ
    · exfalso
      have hgxy : (g : Sym2 V) = s(x, y) := (G.augmented_ends_inl F g).symm.trans hg
      have hadj : G.graph.Adj x y := by
        rw [← G.graph.mem_edgeSet, ← hgxy]
        exact g.2
      have hne : s(x, y) ≠ s(a, b) := fun h ↦
        hnot.1 (congrArg Sum.inl (Subtype.ext (hgxy.trans h).symm))
      exact hy (hx.trans (deleteEdges_adj.mpr ⟨hadj, by simpa using hne⟩).reachable)
    · have hℓ : (ℓ.1 : Sym2 V) = s(x, y) := (G.augmented_ends_inr F ℓ).symm.trans hg
      obtain ⟨P, hP⟩ := (hT.connected.preconnected x y).exists_isPath
      refine ⟨ℓ.1, ℓ.2, x, y, hℓ, P, hP, ?_⟩
      by_contra hnotin
      exact hy (hx.trans (reachable_deleteEdges_iff_exists_walk.mpr ⟨P, hnotin⟩))

/-- For a tree, the feasible sets of links are those whose augmented multigraph is
2-edge-connected. -/
private theorem isFeasible_iff_of_isTree (hT : G.graph.IsTree) (F : Finset G.links) :
    G.IsFeasible F ↔ G.AugmentedTwoEdgeConnected F := by
  rw [isFeasible_iff, augmentedTwoEdgeConnected_iff, EdgeIndexedMultigraph.isTwoEdgeConnected_iff]
  constructor
  · intro hcov
    refine ⟨fun u v ↦ ⟨G.liftWalk F (hT.connected.preconnected u v).some⟩, ?_⟩
    rintro (⟨e, he⟩ | ℓ₀) u v
    · induction e using Sym2.ind with
      | h a b =>
        have hab : G.graph.Adj a b := G.graph.mem_edgeSet.mp he
        have hdet := G.avoids_of_covered hT hab (hcov _ he)
        obtain ⟨q⟩ := hT.connected.preconnected u v
        suffices key : ∀ {w z : V} (_ : G.graph.Walk w z),
            G.Avoids F (.inl ⟨s(a, b), G.graph.mem_edgeSet.mpr hab⟩) w z from key q
        intro w z q
        induction q with
        | nil => exact ⟨.nil _, by simp⟩
        | @cons x y z hxy q ih =>
          refine Avoids.trans ?_ ih
          by_cases hxe : s(x, y) = s(a, b)
          · rcases Sym2.eq_iff.mp hxe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hdet.1
            · exact hdet.2
          · refine ⟨.cons (.inl ⟨s(x, y), G.graph.mem_edgeSet.mpr hxy⟩)
              (G.augmented_ends_inl F _) (.nil _), ?_⟩
            simp only [EdgeIndexedMultigraph.IndexedWalk.edges_cons,
              EdgeIndexedMultigraph.IndexedWalk.edges_nil, List.mem_singleton]
            intro h
            exact hxe (congrArg Subtype.val (Sum.inl_injective h)).symm
    · obtain ⟨q⟩ := hT.connected.preconnected u v
      refine ⟨G.liftWalk F q, fun hf ↦ ?_⟩
      obtain ⟨e, he, -⟩ := G.mem_edges_liftWalk F q hf
      cases he
  · rintro ⟨-, h⟩ e he
    induction e using Sym2.ind with
    | h a b =>
      have hab : G.graph.Adj a b := G.graph.mem_edgeSet.mp he
      obtain ⟨p, hp⟩ := h (.inl ⟨s(a, b), he⟩) a b
      exact G.covered_of_avoids hT hab p hp (Reachable.refl a)
        (isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hab))

end GraphWithLinks

/-- **Feasible link sets are the 2-edge-connected augmentations.** Let $G = (V, E)$ be a spanning
tree with links $L$, and let $F \subseteq L$ be a set of links. Then
$\bigcup_{\ell \in F} P_\ell = E$, where $P_\ell$ is the edge set of the path in $G$ joining the
endpoints of $\ell$, if and only if the multigraph $(V, E \uplus F)$ of the tree edges and the links
of $F$, kept as distinct edges, is 2-edge-connected: any two vertices are joined by a walk in it
and, for every edge $f$ of it, by a walk in it that does not traverse $f$.

Source: as stated on the repository page
[Weighted tree augmentation problem (WTAP)](https://github.com/facebookresearch/atlas-lean/blob/c9d567d5bb8fe078e5c2518fac2f20294e517544/graph/roadmap/ComputerScience/approximation-algorithms/primal-dual-method-for-constrained-forests/tree-and-connectivity-augmentation/weighted-tree-augmentation.md),
which gives no full reference for its first source and credits Greg N. Frederickson and Joseph
JaJa, *Approximation Algorithms for Several Graph Augmentation Problems*, SIAM Journal on
Computing (1981) (not read; unverified), and [Vera Traub and Rico Zenklusen, *A Better-Than-2
Approximation for Weighted Tree Augmentation* (arXiv:2104.07114)][traub2021better] (not read;
unverified). -/
theorem TreeWithLinks.isFeasible_iff_augmentedTwoEdgeConnected {V : Type*} (T : TreeWithLinks V)
    (F : Finset T.links) : T.IsFeasible F ↔ T.AugmentedTwoEdgeConnected F :=
  T.toGraphWithLinks.isFeasible_iff_of_isTree T.isTree F

/-- **Instance of the weighted tree augmentation problem.** An instance of the weighted tree
augmentation problem on a vertex type $V$ consists of a simple graph $G = (V, E)$, which the problem
takes to be a spanning tree, a tree whose vertex set is all of $V$, a finite set $L$ of links,
which are unordered pairs $\{u, v\}$ of distinct vertices, and a weight $w(\ell)$ for each link
$\ell \in L$. The definition does not require $G$ to be a tree, $V$ to be finite or the weights to
be positive.

Source: as defined on the repository page
[Weighted tree augmentation problem (WTAP)](https://github.com/facebookresearch/atlas-lean/blob/c9d567d5bb8fe078e5c2518fac2f20294e517544/graph/roadmap/ComputerScience/approximation-algorithms/primal-dual-method-for-constrained-forests/tree-and-connectivity-augmentation/weighted-tree-augmentation.md),
which gives no full reference for its first source and credits Greg N. Frederickson and Joseph
JaJa, *Approximation Algorithms for Several Graph Augmentation Problems*, SIAM Journal on
Computing (1981) (not read; unverified), and [Vera Traub and Rico Zenklusen, *A Better-Than-2
Approximation for Weighted Tree Augmentation* (arXiv:2104.07114)][traub2021better] (not read;
unverified). -/
structure Instance (V : Type*) extends GraphWithLinks V where
  /-- The weight $w(\ell)$ of a link $\ell$. -/
  weight : links → ℝ

namespace Instance

variable {V : Type*} (I : Instance V)

/-- **Optimal sets of links.** For an instance of the weighted tree augmentation problem with
graph $G = (V, E)$, links $L$ and weights $w$, a set $F \subseteq L$ of links is optimal when it
is feasible, that is, $\bigcup_{\ell \in F} P_\ell = E$ with $P_\ell$ the set of the edges of
paths in $G$ joining the endpoints of $\ell$, and its weight $w(F) = \sum_{\ell \in F} w(\ell)$ is
at most $w(F')$ for every feasible $F' \subseteq L$. The optimal sets are those attaining
$\min\{w(F) : F \subseteq L,\ \bigcup_{\ell \in F} P_\ell = E\}$. The definition does not require
$G$ to be a tree.

Source: as defined on the repository page
[Weighted tree augmentation problem (WTAP)](https://github.com/facebookresearch/atlas-lean/blob/c9d567d5bb8fe078e5c2518fac2f20294e517544/graph/roadmap/ComputerScience/approximation-algorithms/primal-dual-method-for-constrained-forests/tree-and-connectivity-augmentation/weighted-tree-augmentation.md),
which gives no full reference for its first source and credits Greg N. Frederickson and Joseph
JaJa, *Approximation Algorithms for Several Graph Augmentation Problems*, SIAM Journal on
Computing (1981) (not read; unverified), and [Vera Traub and Rico Zenklusen, *A Better-Than-2
Approximation for Weighted Tree Augmentation* (arXiv:2104.07114)][traub2021better] (not read;
unverified). -/
def IsOptimal (F : Finset I.links) : Prop :=
  I.IsFeasible F ∧
    ∀ F' : Finset I.links, I.IsFeasible F' → ∑ ℓ ∈ F, I.weight ℓ ≤ ∑ ℓ ∈ F', I.weight ℓ

theorem isOptimal_iff (F : Finset I.links) :
    I.IsOptimal F ↔ I.IsFeasible F ∧
      ∀ F' : Finset I.links, I.IsFeasible F' → ∑ ℓ ∈ F, I.weight ℓ ≤ ∑ ℓ ∈ F', I.weight ℓ := by
  rw [IsOptimal]

/-- **Optimal link sets are the least-weight 2-edge-connected augmentations.** Let an instance of
the weighted tree augmentation problem have a spanning tree $G = (V, E)$, links $L$ and weights
$w$, and let $F \subseteq L$ be a set of links. Then $F$ is optimal, that is,
$\bigcup_{\ell \in F} P_\ell = E$ with $P_\ell$ the edge set of the path in $G$ joining the
endpoints of $\ell$ and $w(F) = \sum_{\ell \in F} w(\ell)$ is least among such sets, if and only if
the multigraph $(V, E \uplus F)$ of the tree edges and the links of $F$, kept as distinct edges, is
2-edge-connected and $w(F) \le w(F')$ for every $F' \subseteq L$ for which $(V, E \uplus F')$ is
2-edge-connected.

Source: as stated on the repository page
[Weighted tree augmentation problem (WTAP)](https://github.com/facebookresearch/atlas-lean/blob/c9d567d5bb8fe078e5c2518fac2f20294e517544/graph/roadmap/ComputerScience/approximation-algorithms/primal-dual-method-for-constrained-forests/tree-and-connectivity-augmentation/weighted-tree-augmentation.md),
which gives no full reference for its first source and credits Greg N. Frederickson and Joseph
JaJa, *Approximation Algorithms for Several Graph Augmentation Problems*, SIAM Journal on
Computing (1981) (not read; unverified), and [Vera Traub and Rico Zenklusen, *A Better-Than-2
Approximation for Weighted Tree Augmentation* (arXiv:2104.07114)][traub2021better] (not read;
unverified). -/
theorem isOptimal_iff_augmentedTwoEdgeConnected (hI : I.graph.IsTree) (F : Finset I.links) :
    I.IsOptimal F ↔ I.AugmentedTwoEdgeConnected F ∧
      ∀ F' : Finset I.links, I.AugmentedTwoEdgeConnected F' →
        ∑ ℓ ∈ F, I.weight ℓ ≤ ∑ ℓ ∈ F', I.weight ℓ := by
  simp only [isOptimal_iff, I.toGraphWithLinks.isFeasible_iff_of_isTree hI]

end Instance

end Cslib.Algorithms.Lean.Approximation.WeightedTreeAugmentation
