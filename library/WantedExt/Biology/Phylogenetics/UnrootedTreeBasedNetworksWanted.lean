/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.UnrootedTreeBasedNetworks
public import MathlibExt.Combinatorics.Graph.Blob

/-!
# Tree-basedness of an unrooted phylogenetic network and of its blobs

Hendriksen's decomposition of the three notions of tree-basedness of an unrooted phylogenetic
network $N$ (loose, usual and strict) along its blobs: $N$ has one of these properties exactly
when, for every blob $B$ of $N$ with at least two vertices, the network $B_N$ formed by $B$ and the
cut edges of $N$ at $B$ has it, on the ends of these cut edges outside $B$. Blobs are the maximal
connected subgraphs containing no cut edge (`Graph.IsBlob`), taken in the multigraph of $N$
(`Graph.ofSimpleGraph`).

## References

* [M. Hendriksen, *Tree-Based Unrooted Nonbinary Phylogenetic Networks*
  (Proposition 3.5)][hendriksen2017treebased]
-/

@[expose] public section

namespace WantedExt.Biology.Phylogenetics.UnrootedTreeBasedNetworksWanted

open Domains.Biology.Phylogenetics.UnrootedTreeBasedNetworks

/-- **Tree-basedness is decided blob by blob.** Let $N$ be an unrooted phylogenetic network on a
vertex set $V$ with leaf set $X$: $V$ is finite, $X$ is non-empty, $N$ is connected, no vertex has
degree $2$, and the vertices of degree $1$ are exactly the elements of $X$. A cut edge of $N$ is an
edge that alone forms an edge cut (for some set $S$ of vertices it is the only edge with exactly
one end in $S$), and a blob of $N$ is a subgraph of $N$ that is connected, contains no cut edge of
$N$ and is maximal with these properties. For a blob $B$, let $B_N$ be the union of $B$ and of the
cut edges of $N$ with an end in $B$, the ends of these cut edges outside $B$ being its leaves.
Then

* $N$ is loosely tree-based on $X$ exactly when $B_N$ is loosely tree-based on its leaves for every
  blob $B$ of $N$ with at least two vertices;
* $N$ is tree-based on $X$ exactly when $B_N$ is tree-based on its leaves for every blob $B$ of $N$
  with at least two vertices;
* $N$ is strictly tree-based on $X$ exactly when $B_N$ is strictly tree-based on its leaves for
  every blob $B$ of $N$ with at least two vertices.

Here a graph $G$ is loosely tree-based on a set $Y$ of its vertices when $G$ has a spanning tree
whose vertices of degree $1$ are exactly the elements of $Y$; tree-based on $Y$ when it has such a
spanning tree that contains every edge of $G$ between two vertices with degree at least $4$ in $G$
and whose vertices of degree $2$ have degree $3$ in $G$; and strictly tree-based on $Y$ when it has
such a spanning tree that contains every edge of $G$ having an end of degree at least $4$ in $G$.
Degrees count neighbours.

Source: [M. Hendriksen, *Tree-Based Unrooted Nonbinary Phylogenetic Networks*
(Proposition 3.5, p. 7)][hendriksen2017treebased]. -/
public theorem_wanted treeBased_iff_forall_blobNetwork {V : Type*} {N : SimpleGraph V}
    {X : Set V} (hN : IsPhylogeneticNetwork N X) :
    (LooselyTreeBased N X ↔ ∀ B : Graph V (Sym2 V), (Graph.ofSimpleGraph N).IsBlob B →
      B.vertexSet.Nontrivial → LooselyTreeBased (blobNetwork N B) {a | a.1 ∉ B.vertexSet}) ∧
    (TreeBased N X ↔ ∀ B : Graph V (Sym2 V), (Graph.ofSimpleGraph N).IsBlob B →
      B.vertexSet.Nontrivial → TreeBased (blobNetwork N B) {a | a.1 ∉ B.vertexSet}) ∧
    (StrictlyTreeBased N X ↔ ∀ B : Graph V (Sym2 V), (Graph.ofSimpleGraph N).IsBlob B →
      B.vertexSet.Nontrivial → StrictlyTreeBased (blobNetwork N B) {a | a.1 ∉ B.vertexSet})

end WantedExt.Biology.Phylogenetics.UnrootedTreeBasedNetworksWanted
