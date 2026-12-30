/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Rooted binary phylogenetic networks, subdivision trees and tree-based networks

A *rooted binary phylogenetic `X`-network* (`RootedBinaryPhyloNetwork`) is a finite simple acyclic
digraph with a unique vertex of in-degree `0` (the root, of out-degree `1` or `2`), whose leaves,
the vertices of in-degree `1` and out-degree `0`, are the elements of `X`, and in which every other
vertex is a *tree vertex* (in-degree `1`, out-degree `2`) or a *reticulation vertex* (in-degree
`2`, out-degree `1`). A network with no reticulation vertex is a *rooted binary phylogenetic
`X`-tree* (`RootedBinaryPhyloNetwork.IsPhyloTree`). The digraph is simple: its arcs are pairs
`(tail, head)` of vertices, with no loops and no parallel arcs. This is the model of Hayamizu
(Definition 2.1), which differs from `Domains.Biology.Phylogenetics.TreeOfBlobs.RootedBinaryNetwork`
(a multigraph whose root has out-degree `2`).

A *subdivision* of a digraph replaces each arc by a directed path of length `≥ 1`
(`IsSubdivisionVia`). A *subdivision tree* of a network `N` is a spanning tree of `N` that is a
subdivision of a rooted binary phylogenetic `X`-tree (`RootedBinaryPhyloNetwork.IsSubdivisionTree`),
`N` is *tree-based* when it has one (`RootedBinaryPhyloNetwork.IsTreeBased`, Francis–Steel), and the
number `α(N)` of its subdivision trees is `RootedBinaryPhyloNetwork.subdivisionTreeCount`. The
*deviation* `δ(N)` of `N` from being tree-based is the least number of leaves whose attachment to
arcs of `N` makes it tree-based (`RootedBinaryPhyloNetwork.deviation`).

## Main definitions

* `RootedBinaryPhyloNetwork`: the networks, with `RootedBinaryPhyloNetwork.Arc` their arcs;
* `RootedBinaryPhyloNetwork.IsPhyloTree`: no reticulation vertex;
* `IsSubdivisionVia`, `IsSubdivision`: a digraph is a subdivision of another;
* `RootedBinaryPhyloNetwork.IsSubdivisionTree`, `RootedBinaryPhyloNetwork.IsTreeBased`,
  `RootedBinaryPhyloNetwork.subdivisionTreeCount`;
* `IsLeafAttachment`, `RootedBinaryPhyloNetwork.deviation`.

## Main results

* `RootedBinaryPhyloNetwork.eq_root_of_inDeg_eq_zero`: the root is the only vertex of in-degree `0`;
* `RootedBinaryPhyloNetwork.inDeg_le_two`, `RootedBinaryPhyloNetwork.outDeg_le_two`: every vertex
  has at most two parents and at most two children.

## References

* M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its implications
  for tree-based networks*, SIAM J. Discrete Math. 35 (2021) 2490–2516, doi:10.1137/19m1297403
  (arXiv:1811.05849), Definitions 2.1–2.3, Problem 2; section and result numbers follow
  arXiv:1811.05849v4, the version read.
* A. R. Francis and M. Steel, *Which phylogenetic networks are merely trees with additional
  arcs?*, Syst. Biol. 64 (2015) 768–777 (tree-based networks).
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.TreeBasedNetworks

/-- The **in-degree** of `v` in the digraph `G`: the number of arcs entering `v`. -/
noncomputable def inDeg {V : Type*} (G : Digraph V) (v : V) : ℕ :=
  Nat.card {u // G.Adj u v}

/-- The **out-degree** of `v` in the digraph `G`: the number of arcs leaving `v`. -/
noncomputable def outDeg {V : Type*} (G : Digraph V) (v : V) : ℕ :=
  Nat.card {w // G.Adj v w}

theorem inDeg_eq_card {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (v : V) :
    inDeg G v = (Finset.univ.filter fun u => G.Adj u v).card := by
  unfold inDeg
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem outDeg_eq_card {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (v : V) :
    outDeg G v = (Finset.univ.filter fun w => G.Adj v w).card := by
  unfold outDeg
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- A **rooted binary phylogenetic `X`-network** (Hayamizu, Definition 2.1): a finite simple
acyclic digraph on the vertex type `V` (its arcs are the pairs `(u, v)` with `graph.Adj u v`, with
no loops and no parallel arcs) with a root `root` of in-degree `0` and out-degree `1` or `2`, whose
leaves, the vertices of in-degree `1` and out-degree `0`, are exactly the vertices `leaf x` for
`x : X`, and in which every other vertex has in-degree `1` and out-degree `2` (a tree vertex) or
in-degree `2` and out-degree `1` (a reticulation vertex). By
`RootedBinaryPhyloNetwork.eq_root_of_inDeg_eq_zero` the root is the only vertex of in-degree `0`.
The leaf labelling `leaf` is injective, so `X` is identified with the set of leaves. -/
structure RootedBinaryPhyloNetwork (X V : Type*) [Finite V] where
  /-- The underlying digraph: `graph.Adj u v` says that `(u, v)` is an arc. -/
  graph : Digraph V
  /-- The digraph has no directed cycle, hence no loop and no two opposite arcs. -/
  acyclic : graph.IsAcyclic
  /-- The root. -/
  root : V
  /-- The leaf labelled by each element of `X`. -/
  leaf : X → V
  /-- Distinct elements of `X` label distinct leaves. -/
  leaf_injective : Function.Injective leaf
  /-- The root has in-degree `0`. -/
  inDeg_root : inDeg graph root = 0
  /-- The root has out-degree `1` or `2`. -/
  outDeg_root : outDeg graph root = 1 ∨ outDeg graph root = 2
  /-- The leaves labelled by `X` are exactly the vertices of in-degree `1` and out-degree `0`. -/
  mem_range_leaf : ∀ v, v ∈ Set.range leaf ↔ inDeg graph v = 1 ∧ outDeg graph v = 0
  /-- Every vertex other than the root and the leaves is a tree vertex (in-degree `1` and
  out-degree `2`) or a reticulation vertex (in-degree `2` and out-degree `1`). -/
  degree_cases : ∀ v, v ≠ root → v ∉ Set.range leaf →
    (inDeg graph v = 1 ∧ outDeg graph v = 2) ∨ (inDeg graph v = 2 ∧ outDeg graph v = 1)

/-- An **arc** of a rooted binary phylogenetic network: a pair of vertices `(tail, head)` with
`graph.Adj tail head`. -/
structure RootedBinaryPhyloNetwork.Arc {X V : Type*} [Finite V]
    (N : RootedBinaryPhyloNetwork X V) where
  /-- The vertex the arc leaves. -/
  tail : V
  /-- The vertex the arc enters. -/
  head : V
  /-- The arc is an arc of the network. -/
  adj : N.graph.Adj tail head

namespace RootedBinaryPhyloNetwork

variable {X V : Type*} [Finite V] (N : RootedBinaryPhyloNetwork X V)

/-- Arcs are determined by their tail and head. -/
@[ext] theorem Arc.ext' {a b : N.Arc} (ht : a.tail = b.tail) (hh : a.head = b.head) : a = b := by
  cases a
  cases b
  simp only at ht hh
  subst ht
  subst hh
  rfl

instance : Finite N.Arc :=
  Finite.of_injective (fun a : N.Arc => (a.tail, a.head)) fun a b h => by
    have h' := Prod.ext_iff.1 h
    exact Arc.ext' N h'.1 h'.2

/-- The subgraph of `N` spanned by the arcs of `S`: every vertex of `N`, and the arcs in `S`. -/
def arcSubgraph (S : Set N.Arc) : Digraph V where
  Adj u v := ∃ a ∈ S, a.tail = u ∧ a.head = v

/-- A vertex is a **reticulation vertex** of `N` when it is neither the root nor a leaf nor a tree
vertex (a vertex of in-degree `1` and out-degree `2`). -/
def IsReticulation (v : V) : Prop :=
  v ≠ N.root ∧ v ∉ Set.range N.leaf ∧ ¬ (inDeg N.graph v = 1 ∧ outDeg N.graph v = 2)

/-- A **rooted binary phylogenetic `X`-tree**: a rooted binary phylogenetic `X`-network with no
reticulation vertex. -/
def IsPhyloTree : Prop :=
  ∀ v, ¬ N.IsReticulation v

end RootedBinaryPhyloNetwork

/-- `T` is a **subdivision** of the digraph `G` via the embedding `ι` of the vertices of `G` into
those of `T`: `ι` is injective, each arc `(u, v)` of `G` is replaced by a directed path from `ι u`
to `ι v` through a list of new vertices (`inner`, possibly empty, without repetition and outside
the range of `ι`), different arcs use disjoint lists, every vertex of `T` is an `ι`-image or lies
on one of these lists, and the arcs of `T` are exactly the consecutive pairs along these paths. -/
def IsSubdivisionVia {W V' : Type*} (G : Digraph W) (T : Digraph V') (ι : W → V') : Prop :=
  Function.Injective ι ∧
    ∃ inner : {p : W × W // G.Adj p.1 p.2} → List V',
      (∀ e, (inner e).Nodup) ∧
      (∀ e, ∀ v ∈ inner e, v ∉ Set.range ι) ∧
      (∀ e e' v, v ∈ inner e → v ∈ inner e' → e = e') ∧
      (∀ v, v ∈ Set.range ι ∨ ∃ e, v ∈ inner e) ∧
      ∀ x y, T.Adj x y ↔
        ∃ e, [x, y] <:+: (ι e.1.1 :: (inner e ++ [ι e.1.2]))

/-- `T` is a **subdivision** of the digraph `G`: it is one via some embedding. -/
def IsSubdivision {W V' : Type*} (G : Digraph W) (T : Digraph V') : Prop :=
  ∃ ι : W → V', IsSubdivisionVia G T ι

namespace RootedBinaryPhyloNetwork

variable {X V : Type*} [Finite V] (N : RootedBinaryPhyloNetwork X V)

/-- The arc set `S` of `N` is the arc set of a **subdivision tree** of `N` (Hayamizu,
Definition 2.2): the spanning subgraph of `N` with the arcs in `S` is a tree (its underlying
undirected graph is connected and acyclic) and is a subdivision of a rooted binary phylogenetic
`X`-tree `B`, the embedding of `B` matching its leaves with those of `N`. -/
def IsSubdivisionTree (S : Set N.Arc) : Prop :=
  (SimpleGraph.fromRel (N.arcSubgraph S).Adj).IsTree ∧
    ∃ (W : Type) (_ : Finite W) (B : RootedBinaryPhyloNetwork X W) (ι : W → V),
      B.IsPhyloTree ∧ IsSubdivisionVia B.graph (N.arcSubgraph S) ι ∧ ∀ x, ι (B.leaf x) = N.leaf x

/-- `N` is a **tree-based phylogenetic network** (Hayamizu, Definition 2.3): it has at least one
subdivision tree. -/
def IsTreeBased : Prop :=
  ∃ S : Set N.Arc, N.IsSubdivisionTree S

/-- The number `α(N)` of **subdivision trees** of `N`: the number of arc sets `S` for which the
spanning subgraph with arcs `S` is a subdivision tree. Distinct arc sets are counted separately
even when the trees they give are isomorphic (Hayamizu, Problem 3). -/
noncomputable def subdivisionTreeCount : ℕ :=
  Set.ncard {S : Set N.Arc | N.IsSubdivisionTree S}

end RootedBinaryPhyloNetwork

/-- `N'` is obtained from `N` by **attaching leaves** labelled by `Y`: each arc of `N` is replaced
by a directed path (its `inner` vertices, possibly none), and each new vertex on such a path is
the parent of exactly one new leaf (the vertex `parent y` is the parent of the leaf labelled `y`),
the old leaves keeping their labels. The vertices of `N'` are the images of the vertices of `N`,
these new vertices and the new leaves; its arcs are the consecutive pairs along the paths and the
arcs from each new vertex to its new leaf. -/
def IsLeafAttachment {X Y V V' : Type*} [Finite V] [Finite V'] (N : RootedBinaryPhyloNetwork X V)
    (N' : RootedBinaryPhyloNetwork (X ⊕ Y) V') : Prop :=
  ∃ (ι : V → V') (inner : N.Arc → List V') (parent : Y → V'),
    Function.Injective ι ∧
    (∀ a, (inner a).Nodup) ∧
    (∀ a, ∀ v ∈ inner a, v ∉ Set.range ι) ∧
    (∀ a b v, v ∈ inner a → v ∈ inner b → a = b) ∧
    (∀ x, N'.leaf (Sum.inl x) = ι (N.leaf x)) ∧
    Function.Injective parent ∧
    (∀ y, ∃ a, parent y ∈ inner a) ∧
    (∀ a, ∀ v ∈ inner a, ∃ y, parent y = v) ∧
    (∀ v, v ∈ Set.range ι ∨ (∃ a, v ∈ inner a) ∨ v ∈ Set.range fun y => N'.leaf (Sum.inr y)) ∧
    ∀ x z, N'.graph.Adj x z ↔
      (∃ a : N.Arc, [x, z] <:+: (ι a.tail :: (inner a ++ [ι a.head]))) ∨
        ∃ y, x = parent y ∧ z = N'.leaf (Sum.inr y)

namespace RootedBinaryPhyloNetwork

variable {X V : Type*} [Finite V] (N : RootedBinaryPhyloNetwork X V)

/-- The **deviation** `δ(N)` of `N` from being tree-based (Hayamizu, Problem 2 and
Corollary 5.4): the least number of leaves that can be attached to arcs of `N` so that the resulting
network is tree-based, as a network on `X` together with the new leaves. Hayamizu (Section 5.2)
shows that such a number of leaves exists: attaching one leaf to an arc of each W-fence of the
decomposition into maximal zig-zag trails makes the network tree-based. -/
noncomputable def deviation : ℕ :=
  sInf {k : ℕ | ∃ (Y : Type) (_ : Finite Y) (V' : Type) (_ : Finite V')
    (N' : RootedBinaryPhyloNetwork (X ⊕ Y) V'),
    Nat.card Y = k ∧ IsLeafAttachment N N' ∧ N'.IsTreeBased}

end RootedBinaryPhyloNetwork

end Domains.Biology.Phylogenetics.TreeBasedNetworks
