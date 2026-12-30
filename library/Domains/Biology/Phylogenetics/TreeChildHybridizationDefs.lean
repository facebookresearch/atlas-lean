/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Enumerative.RootedBinaryTreeCount
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Chain

/-!
# Network codes, displayed planar trees and sequences: definitions

The network and sequence definitions of the statement of
`WantedExt.Biology.TreeChildHybridizationWanted`, in a proved module that proofs can import.
"The source", in the docstrings that name no work, is the work of van Iersel, Janssen, Jones,
Murakami and Zeh that this statement cites.

## Main definitions

* `Network`, `IsNetwork`: finite network codes, and the phylogenetic networks among them;
* `TreeChild`, `hybridization`: the tree-child property and the reticulation number;
* `Embeds`, `Displays`: embeddings of planar binary trees in a network;
* `Sequence`, `weight`: sequences of pairs with a final entry, and their weights;
* `encodeTree`: the preorder code of a planar binary tree.

## References

* L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, "A Practical Fixed-Parameter
  Algorithm for Constructing Tree-Child Networks from Multiple Binary Trees", arXiv:1907.08474v1
  (2019), Sections 2.2 and 2.3
-/

@[expose] public section

namespace WantedExt.Biology.TreeChildHybridizationWanted

open MathlibExt.Biology.Phylogenetics.TreeCount

/-- A finite network code: a vertex count `vertices`, a root `root`, a list `arcs` of arcs,
where `(u, v)` is an arc from `u` to `v`, and a list `labels`, where `labels[x]` is the vertex
carrying taxon `x`. Vertices are natural numbers. -/
structure Network where
  /-- **Vertex count of a network code.** The number of vertices of the network code.

  Source: derived here. -/
  vertices : ℕ
  /-- **Root of a network code.** The vertex of the network code that is its root.

  Source: derived here. -/
  root : ℕ
  /-- **Arcs of a network code.** The list of arcs of the network code, where `(u, v)` is an arc
  from `u` to `v`.

  Source: derived here. -/
  arcs : List (ℕ × ℕ)
  /-- **Labels of a network code.** The list of labels of the network code, where `labels[x]` is
  the vertex carrying taxon `x`.

  Source: derived here. -/
  labels : List ℕ

/-- **Arc relation of a network code.** `Arc N u v` holds when `(u, v)` is an entry of `N.arcs`,
an arc of `N` from `u` to `v`.

Source: derived here. -/
def Arc (N : Network) (u v : ℕ) : Prop := (u, v) ∈ N.arcs

/-- **In-degree in a network code.** `indegree N v` is the number of entries of `N.arcs` whose
second component is `v`.

Source: derived here. -/
def indegree (N : Network) (v : ℕ) : ℕ :=
  (N.arcs.filter fun e => e.2 == v).length

/-- **Out-degree in a network code.** `outdegree N v` is the number of entries of `N.arcs` whose
first component is `v`.

Source: derived here. -/
def outdegree (N : Network) (v : ℕ) : ℕ :=
  (N.arcs.filter fun e => e.1 == v).length

/-- `N` is a network on the taxa `0, …, n-1`. Its root, its labels and the endpoints of its
arcs are vertices below `N.vertices`; no arc is listed twice; its `n` labels are distinct; it
has no directed cycle; and every vertex below `N.vertices` is reachable from the root. If
`n = 1`, it is the single vertex `N.root`, with no arcs, carrying the taxon `0`. Otherwise the
root carries no taxon and has indegree `0` and outdegree `2`, each labelled vertex has
indegree `1` and outdegree `0`, and every other vertex below `N.vertices` has indegree `1` and
outdegree `2`, or indegree at least `2` and outdegree `1`. These are the phylogenetic networks
of Section 2.1 of the source. -/
def IsNetwork (n : ℕ) (N : Network) : Prop :=
  N.root < N.vertices ∧ N.arcs.Nodup ∧ N.labels.Nodup ∧ N.labels.length = n ∧
  (∀ v ∈ N.labels, v < N.vertices) ∧
  (∀ e ∈ N.arcs, e.1 < N.vertices ∧ e.2 < N.vertices) ∧
  (∀ v < N.vertices, ¬ Relation.TransGen (Arc N) v v) ∧
  (∀ v < N.vertices, Relation.ReflTransGen (Arc N) N.root v) ∧
  (if n = 1 then N.vertices = 1 ∧ N.arcs = [] ∧ N.labels = [N.root]
   else N.root ∉ N.labels ∧ ∀ v < N.vertices,
     if v = N.root then indegree N v = 0 ∧ outdegree N v = 2
     else if v ∈ N.labels then indegree N v = 1 ∧ outdegree N v = 0
     else (indegree N v = 1 ∧ outdegree N v = 2) ∨
       (2 ≤ indegree N v ∧ outdegree N v = 1))

/-- Each non-leaf has a child of indegree one, including a leaf child. -/
def TreeChild (N : Network) : Prop :=
  ∀ v < N.vertices, outdegree N v ≠ 0 →
    ∃ w, Arc N v w ∧ indegree N w = 1

/-- The reticulation number of `N`: the sum, over the vertices `v` below `N.vertices`, of the
indegree of `v` minus one, truncated at `0`. Reticulations may have indegree greater than
two. -/
def hybridization (N : Network) : ℕ :=
  ((List.range N.vertices).map fun v => indegree N v - 1).sum

/-- **Arcs along a list of vertices.** `pathArcs p` is the finite set of the pairs of consecutive
entries of the list `p`.

Source: derived here. -/
def pathArcs (p : List ℕ) : Finset (ℕ × ℕ) := (p.zip p.tail).toFinset

/-- **Directed path in a network code.** `DirectedPath N u v p` holds when the list of vertices
`p` starts at `u`, ends at `v`, has at least two entries, none of them repeated, and each pair of
consecutive entries is an arc of `N`.

Source: derived here. -/
def DirectedPath (N : Network) (u v : ℕ) (p : List ℕ) : Prop :=
  p.head? = some u ∧ p.getLast? = some v ∧ 2 ≤ p.length ∧
    p.Nodup ∧ p.IsChain (Arc N)

/-- `Embeds N T v E`: the planar tree `T` embeds in `N` with its root at the vertex `v`, using
exactly the arcs in `E`. A leaf `x` embeds at the vertex `labels[x]`, using no arcs. A node
with subtrees `l` and `r` embeds at `v` when `l` embeds at a vertex `a` using `E`, `r` embeds
at a vertex `b` using `F`, and there are directed paths from `v` to `a` and from `v` to `b`,
each with at least one arc and no repeated vertex, such that the arc sets of the two paths,
`E` and `F` are pairwise disjoint; the node then uses the arcs of both paths together with `E`
and `F`. So the paths of different edges of `T` share no arc, also across different subtrees.
This is a recursive form of the embeddings of Section 2.2 of the source. -/
inductive Embeds (N : Network) : PlaneTree ℕ → ℕ → Finset (ℕ × ℕ) → Prop where
  | leaf (x v : ℕ) (h : N.labels[x]? = some v) : Embeds N (.leaf x) v ∅
  | node (l r : PlaneTree ℕ) (v a b : ℕ) (p q : List ℕ)
      (E F : Finset (ℕ × ℕ))
      (hl : Embeds N l a E) (hr : Embeds N r b F)
      (hp : DirectedPath N v a p) (hq : DirectedPath N v b q)
      (hd : [pathArcs p, pathArcs q, E, F].Pairwise Disjoint) :
      Embeds N (.node l r) v (pathArcs p ∪ pathArcs q ∪ E ∪ F)

/-- **Display of a planar tree by a network code.** `Displays N T` holds when the planar tree `T`
embeds in `N` (`Embeds`) with its root at some vertex, using some set of arcs.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, "A Practical Fixed-Parameter
Algorithm for Constructing Tree-Child Networks from Multiple Binary Trees", arXiv:1907.08474v1
(2019), Section 2.2, where a network displays a tree when the tree has an
embedding into it. -/
def Displays (N : Network) (T : PlaneTree ℕ) : Prop :=
  ∃ v E, Embeds N T v E

/-- **Sequence of pairs with a final entry.** A sequence `S` has a list `S.pairs` of ordered pairs
and a final entry `S.terminal`.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh, "A Practical Fixed-Parameter
Algorithm for Constructing Tree-Child Networks from Multiple Binary Trees", arXiv:1907.08474v1
(2019), Section 2.3, where a tree-child cherry picking sequence for a set of
trees is a sequence of pairs of taxa followed by a single final entry $(x, -)$. -/
structure Sequence where
  /-- **Pairs of a sequence.** The list of ordered pairs of the sequence, in order.

  Source: derived here. -/
  pairs : List (ℕ × ℕ)
  /-- **Final entry of a sequence.** The final entry of the sequence, which follows its pairs.

  Source: derived here. -/
  terminal : ℕ

/-- The weight of a sequence on `n` taxa: its number of pairs, plus one for the final singleton
entry, minus `n`, computed in the integers. -/
def weight (n : ℕ) (S : Sequence) : ℤ := (S.pairs.length : ℤ) + 1 - n

def encodeTree : PlaneTree ℕ → List ℕ
  | .leaf x => [0, x]
  | .node l r => 1 :: (encodeTree l ++ encodeTree r)

end WantedExt.Biology.TreeChildHybridizationWanted
