/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Chain
public import MathlibExt.Combinatorics.Enumerative.RootedBinaryTreeCount

/-!
# Network codes and displayed trees: definitions

The definitions of `WantedExt.Biology.TreeChildHybridizationWanted` on network codes that proved
modules use: network codes, their arcs, in-degrees and out-degrees, the reticulation number,
directed paths, the embeddings and display of planar trees, and the preorder code of a planar tree.
They are moved here unchanged, with their names, so that proved modules can import them;
`WantedExt.Biology.TreeChildHybridizationWanted` imports this module. Where a docstring below says
"the source", it is the work that `WantedExt.Biology.TreeChildHybridizationWanted` cites.
-/

@[expose] public section

namespace WantedExt.Biology.TreeChildHybridizationWanted

open MathlibExt.Biology.Phylogenetics.TreeCount

/-- A finite network code: a vertex count `vertices`, a root `root`, a list `arcs` of arcs,
where `(u, v)` is an arc from `u` to `v`, and a list `labels`, where `labels[x]` is the vertex
carrying taxon `x`. Vertices are natural numbers. -/
structure Network where
  vertices : ℕ
  root : ℕ
  arcs : List (ℕ × ℕ)
  labels : List ℕ

def Arc (N : Network) (u v : ℕ) : Prop := (u, v) ∈ N.arcs

def indegree (N : Network) (v : ℕ) : ℕ :=
  (N.arcs.filter fun e => e.2 == v).length

def outdegree (N : Network) (v : ℕ) : ℕ :=
  (N.arcs.filter fun e => e.1 == v).length

/-- The reticulation number of `N`: the sum, over the vertices `v` below `N.vertices`, of the
indegree of `v` minus one, truncated at `0`. Reticulations may have indegree greater than
two. -/
def hybridization (N : Network) : ℕ :=
  ((List.range N.vertices).map fun v => indegree N v - 1).sum

def pathArcs (p : List ℕ) : Finset (ℕ × ℕ) := (p.zip p.tail).toFinset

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

def Displays (N : Network) (T : PlaneTree ℕ) : Prop :=
  ∃ v E, Embeds N T v E

def encodeTree : PlaneTree ℕ → List ℕ
  | .leaf x => [0, x]
  | .node l r => 1 :: (encodeTree l ++ encodeTree r)

end WantedExt.Biology.TreeChildHybridizationWanted
