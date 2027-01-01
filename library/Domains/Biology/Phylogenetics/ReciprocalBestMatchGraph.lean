/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.AhoTreeCharacterization
public import Mathlib.Combinatorics.Digraph.Orientation

/-!
# Reciprocal best match graphs

A rooted tree whose leaves are genes coloured by their species defines a best match relation: a
leaf $y$ is a best match of a leaf $x$ of another colour when no leaf of the colour of $y$ has a
strictly lower last common ancestor with $x$. Two leaves of different colours are reciprocal best
matches when each is a best match of the other, and the graph of reciprocal best matches is the
reciprocal best match graph of the tree. This module defines that graph, what it means for a tree to
explain a coloured graph as its reciprocal best match graph, the graphs that are explained by some
tree, and the restriction of a tree to a set of leaves.

Trees are represented by their cluster systems, as in
`Domains.Biology.Phylogenetics.AhoTreeCharacterization`, whose best match graph
`WantedExt.Biology.AhoTreeCharacterizationWanted.bestMatchGraph` this module reuses.

## Main definitions

* `Domains.Biology.Phylogenetics.ReciprocalBestMatchGraph.reciprocalBestMatchGraph`: the
  reciprocal best match graph of a leaf-coloured tree.
* `Domains.Biology.Phylogenetics.ReciprocalBestMatchGraph.ExplainsReciprocal` and
  `Domains.Biology.Phylogenetics.ReciprocalBestMatchGraph.IsReciprocalBestMatchGraph`: a tree
  explains a coloured graph, and a coloured graph is explained by some tree.
* `Domains.Biology.Phylogenetics.ReciprocalBestMatchGraph.restrictToLeaves`: the restriction of a
  tree to a set of leaves, as a cluster system on that set.

## References

* [M. Geiß, P. F. Stadler and M. Hellmuth, *Reciprocal Best Match Graphs* (arXiv:1903.07920v5,
  Section 2 and Definitions 1–3)][geiss2019reciprocal]
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.ReciprocalBestMatchGraph

open Cslib.Bioinformatics.Phylogenetics.Splits (IsHierarchy)
open WantedExt.Biology.AhoTreeCharacterizationWanted (bestMatchGraph)

variable {α : Type*} [Fintype α] [DecidableEq α] {S : Type*}

/-- **Reciprocal best match graph of a leaf-coloured tree.** Let $L$ be a finite set of leaves,
let $\sigma : L \to S$ be a colouring of the leaves, and let $H$ be a family of subsets of $L$
(for a rooted tree $T$ on $L$, its clusters). For leaves $x$ and $y$ write
$\operatorname{lca}(x, y)$ for the intersection of all members of $H$ containing both $x$ and $y$;
for the clusters of a tree, this is the cluster below the last common ancestor of $x$ and $y$. A
leaf $y$ is a best match of a leaf $x$ when
$\operatorname{lca}(x, y) \subseteq \operatorname{lca}(x, y')$ for every leaf $y'$ with
$\sigma(y') = \sigma(y)$. The reciprocal best match graph of $(H, \sigma)$ is the undirected
graph on $L$ in which $x$ and $y$ are adjacent exactly when $\sigma(x) \ne \sigma(y)$, $y$ is a
best match of $x$ and $x$ is a best match of $y$: it keeps the pairs that are joined by arcs in
both directions in the best match graph of $(H, \sigma)$. Adjacent leaves have different colours,
so the graph has no loops. The definition accepts every colouring.

Source: [M. Geiß, P. F. Stadler and M. Hellmuth, *Reciprocal Best Match Graphs* (arXiv:1903.07920v5,
Definitions 1 and 2)][geiss2019reciprocal], which is stated there for a surjective colouring with
at least two colours. -/
noncomputable def reciprocalBestMatchGraph (H : Finset (Finset α)) (σ : α → S) : SimpleGraph α :=
  (bestMatchGraph H σ).toSimpleGraphStrict

/-- **A leaf-coloured tree explains a coloured graph.** Let $L$ be a finite set of leaves, let
$\sigma : L \to S$ be a colouring of the leaves, let $G$ be an undirected graph on $L$, and let $H$
be a family of subsets of $L$. Then $(H, \sigma)$ explains $(G, \sigma)$ when $H$ is a hierarchy on
$L$, so the cluster system of a rooted phylogenetic tree with leaf set $L$, and $G$ is the
reciprocal best match graph of $(H, \sigma)$: two leaves are adjacent in $G$ exactly when they have
different colours and are reciprocal best matches. A hierarchy on $L$ is a family of nonempty
subsets of $L$ that contains $L$ and every singleton and in which any two members are nested or
disjoint.

The definition accepts every colouring, including one with a single colour.

Source: [M. Geiß, P. F. Stadler and M. Hellmuth, *Reciprocal Best Match Graphs* (arXiv:1903.07920v5,
Definition 2)][geiss2019reciprocal], which is stated there for a surjective colouring with at
least two colours. -/
def ExplainsReciprocal (H : Finset (Finset α)) (G : SimpleGraph α) (σ : α → S) : Prop :=
  IsHierarchy Finset.univ H ∧ reciprocalBestMatchGraph H σ = G

/-- **Reciprocal best match graph.** Let $L$ be a finite set of leaves, let $\sigma : L \to S$ be a
colouring of the leaves, and let $G$ be an undirected graph on $L$. Then $(G, \sigma)$ is a
reciprocal best match graph (RBMG) when some leaf-coloured rooted phylogenetic tree with leaf set
$L$ and colouring $\sigma$ explains it: some hierarchy $H$ on $L$ has $G$ as its reciprocal best
match graph.

The definition accepts every colouring, including one with a single colour.

Source: [M. Geiß, P. F. Stadler and M. Hellmuth, *Reciprocal Best Match Graphs* (arXiv:1903.07920v5,
Definition 3)][geiss2019reciprocal], which is stated there for a surjective colouring with at
least two colours. -/
def IsReciprocalBestMatchGraph (G : SimpleGraph α) (σ : α → S) : Prop :=
  ∃ H : Finset (Finset α), ExplainsReciprocal H G σ

/-- **Restriction of a tree to a set of leaves.** Let $X$ be a finite set of leaves, let $H$ be a
family of subsets of $X$ (for a rooted tree $T$ on $X$, its clusters), and let $L \subseteq X$. The
restriction of $H$ to $L$ is the family of the nonempty sets $C \cap L$ for $C \in H$, as subsets
of $L$. For the clusters $H$ of a rooted tree $T$ on $X$, it represents by clusters the restriction
$T|_L$ of $T$ to $L$: the tree with leaf set $L$ obtained from the smallest subtree of $T$
containing $L$ by suppressing its vertices of degree two other than the root.

Source: introduced here, to represent by clusters the restriction $T|_L$ defined in
[M. Geiß, P. F. Stadler and M. Hellmuth, *Reciprocal Best Match Graphs* (arXiv:1903.07920v5,
Section 2)][geiss2019reciprocal]. -/
def restrictToLeaves (H : Finset (Finset α)) (L : Set α) [DecidablePred (· ∈ L)] :
    Finset (Finset L) :=
  (H.image fun C => C.subtype (· ∈ L)).filter Finset.Nonempty

end Domains.Biology.Phylogenetics.ReciprocalBestMatchGraph
