/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.AhoTreeCharacterization

/-!
# Umbrella vertices, support sets and support leaves

In a digraph whose vertices are coloured, an umbrella vertex has an arc to every vertex of a
different colour, and a support set is a largest set of umbrella vertices that contains every
in-neighbour of each of its members. In a rooted tree, the support leaves of a vertex are its
children that are leaves. These definitions serve the target statement that, for a two-coloured
best match graph, the support leaves of the root of its least resolved tree form its support set.

Trees are represented by their cluster systems, as in
`Domains.Biology.Phylogenetics.AhoTreeCharacterization`, whose best match graphs and least resolved
trees are used with these definitions.

## Main definitions

* `Domains.Biology.Phylogenetics.TwoColoredBestMatchGraph.umbrellaVertices`: the umbrella vertices
  of a coloured digraph.
* `Domains.Biology.Phylogenetics.TwoColoredBestMatchGraph.IsSupportSet`: a support set of a
  coloured digraph.
* `Domains.Biology.Phylogenetics.TwoColoredBestMatchGraph.supportLeaves`: the support leaves of a
  vertex of a rooted tree, given by its cluster.

## References

* [D. Schaller, M. Geiß, M. Hellmuth and P. F. Stadler, *Least resolved trees for two-colored best
  match graphs* (arXiv:2101.07000v1, Section 4, Definitions 6–8)][schaller2021leastresolved]
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.TwoColoredBestMatchGraph

variable {α : Type*} {S : Type*}

/-- **Umbrella vertices.** Let $G$ be a digraph on a set $L$ of vertices and let
$\sigma : L \to S$ be a colouring of the vertices. A vertex $x$ is an umbrella vertex of
$(G, \sigma)$ when it has an arc $x \to y$ to every vertex $y$ with $\sigma(y) \ne \sigma(x)$.
When no arc joins two vertices of the same colour, as in a best match graph, this says that the
out-neighbours of $x$ are exactly the vertices whose colour differs from that of $x$. The source
states the definition for two colours; here any set $S$ of colours is allowed.

Source: [D. Schaller, M. Geiß, M. Hellmuth and P. F. Stadler, *Least resolved trees for two-colored
best match graphs* (arXiv:2101.07000v1, Definition 7)][schaller2021leastresolved]. -/
def umbrellaVertices (G : Digraph α) (σ : α → S) : Set α :=
  {x | ∀ y, σ y ≠ σ x → G.Adj x y}

/-- **Support set.** Let $G$ be a digraph on a set $L$ of vertices and let $\sigma : L \to S$ be a
colouring of the vertices. A set $A \subseteq L$ is a support set of $(G, \sigma)$ when it is
maximal under inclusion among the sets $B$ of umbrella vertices of $(G, \sigma)$ that contain
every in-neighbour of each of their members: $B$ consists of umbrella vertices, and every arc
$y \to x$ with $x \in B$ has $y \in B$. The source states the definition for two colours; here any
set $S$ of colours is allowed.

Source: [D. Schaller, M. Geiß, M. Hellmuth and P. F. Stadler, *Least resolved trees for two-colored
best match graphs* (arXiv:2101.07000v1, Definition 8)][schaller2021leastresolved]. -/
def IsSupportSet (G : Digraph α) (σ : α → S) (A : Set α) : Prop :=
  Maximal (fun B : Set α => B ⊆ umbrellaVertices G σ ∧ ∀ x ∈ B, ∀ y, G.Adj y x → y ∈ B) A

/-- **Support leaves.** Let $H$ be a family of subsets of a set $L$ of leaves, the clusters of a
rooted tree $T$ on $L$, and let $C \subseteq L$ be the cluster of a vertex $u$ of $T$, the set of
leaves below $u$; for the root, $C = L$. The support leaves of $u$ are its children that are
leaves. In terms of clusters, they are the leaves $x$ with $\{x\} \subsetneq C$ such that no
cluster $D \in H$ satisfies $\{x\} \subsetneq D \subsetneq C$.

Source: [D. Schaller, M. Geiß, M. Hellmuth and P. F. Stadler, *Least resolved trees for two-colored
best match graphs* (arXiv:2101.07000v1, Definition 6)][schaller2021leastresolved]. -/
def supportLeaves (H : Finset (Finset α)) (C : Finset α) : Set α :=
  {x | {x} ⊂ C ∧ ∀ D ∈ H, {x} ⊂ D → ¬ D ⊂ C}

end Domains.Biology.Phylogenetics.TwoColoredBestMatchGraph
