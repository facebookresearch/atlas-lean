/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TBRDistanceDefs
public import Domains.Biology.ComputationalBiology.CherryDistribution

/-!
# Convex characters with large states

A *character* on the taxa of an unrooted binary phylogenetic tree is a partition of the taxa into
nonempty blocks, its *states*, and it is *convex* when the minimal subtrees spanning the leaves of
distinct states have no vertex in common. This file defines convex characters, the number
$g_k(T)$ of convex characters on a tree $T$ all of whose states have at least $k$ taxa,
caterpillars and fully $k$-loaded trees: the objects of Kelk and Meuwese's bounds on $g_k$.

## Main definitions

* `IsConvexCharacter T F`: the partition `F` of the taxa is a convex character on `T`.
* `convexCharacterCount k T`: the number $g_k(T)$.
* `IsCaterpillar T`: `T` has exactly two cherries, or at most three taxa.
* `IsFullyLoaded k T`: `T` is fully $k$-loaded.

## Implementation notes

The trees are `UnrootedBinaryTree`s and the characters are `Finpartition`s of the whole taxon set.
The vertex set of the minimal subtree spanning a set of taxa is `spanVerts`, the vertices on the
paths between their leaves, which also gives the vertex-disjointness condition of agreement
forests. Cherries are counted by `cherryCount`, and `edgeSplits` lists the taxon sets of the two
sides of every edge.

Kelk and Meuwese build a fully $k$-loaded tree on $n$ taxa from a scaffold tree on
$\lceil n/(k-1) \rceil$ taxa, replacing every leaf of the scaffold by a subtree on $k - 1$ taxa,
except possibly one leaf, which is replaced by a subtree on $n \bmod (k-1)$ taxa. The taxon sets of
the replacing subtrees partition the taxa. When the scaffold has at least two taxa, each of these
sets is one side of the edge that joins its subtree to the rest of the tree; when the scaffold has
a single taxon, the only set is the whole taxon set. Conversely, collapsing to a leaf the subtree
on each block of such a partition with at least two blocks leaves a scaffold. `IsFullyLoaded` asks
for the partition, so no grafting operation on trees is needed.

Kelk and Meuwese also count the trees on one, two or three taxa as caterpillars. An
`UnrootedBinaryTree` has at least two taxa, so `IsCaterpillar` adds the trees on two or three taxa
to the trees with exactly two cherries.

## References

* [S. Kelk and R. Meuwese, *Sharp upper and lower bounds on a restricted class of convex
  characters*][kelk2021sharp]
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.ConvexCharacters

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.CherryDistributionWanted

variable {X : Type} [Fintype X] [DecidableEq X]

/-- **Convex characters.** Let $T$ be an unrooted binary phylogenetic tree on a finite set $X$ of
taxa. A character on $X$ is a partition $F$ of $X$ into nonempty blocks, its states, with any
number of states. It is convex on $T$ when, for any two distinct states $A$ and $B$, the minimal
subtrees $T[A]$ and $T[B]$ spanning their leaves have no vertex in common. The vertices of $T[A]$
are the vertices on the path between the leaves of some two taxa of $A$, the two taxa possibly
equal.

Source: [S. Kelk and R. Meuwese, *Sharp upper and lower bounds on a restricted class of convex
characters* (§2, p. 2)][kelk2021sharp]. -/
def IsConvexCharacter (T : UnrootedBinaryTree X) (F : Finpartition (Finset.univ : Finset X)) :
    Prop :=
  ∀ A ∈ F.parts, ∀ B ∈ F.parts, A ≠ B → Disjoint (spanVerts T A) (spanVerts T B)

/-- **Number of convex characters with large states.** For a natural number $k$ and an unrooted
binary phylogenetic tree $T$ on a finite set $X$ of taxa, $g_k(T)$ is the number of characters on
$X$ that are convex on $T$ and all of whose states have at least $k$ taxa.

Source: [S. Kelk and R. Meuwese, *Sharp upper and lower bounds on a restricted class of convex
characters* (§2, p. 2)][kelk2021sharp]. -/
noncomputable def convexCharacterCount (k : ℕ) (T : UnrootedBinaryTree X) : ℕ :=
  Nat.card {F : Finpartition (Finset.univ : Finset X) //
    IsConvexCharacter T F ∧ ∀ A ∈ F.parts, k ≤ A.card}

omit [DecidableEq X] in
/-- **Caterpillar trees.** An unrooted binary phylogenetic tree $T$ on a finite set $X$ of $n$ taxa
is a caterpillar when it has exactly two cherries or $n \le 3$. A cherry of $T$ is a pair of
distinct taxa whose leaves are adjacent to a common vertex.

Source: [S. Kelk and R. Meuwese, *Sharp upper and lower bounds on a restricted class of convex
characters* (§3, p. 3)][kelk2021sharp], which defines the caterpillars on $n \ge 4$ taxa as the
trees with exactly two cherries and also counts the trees on at most three taxa as
caterpillars. -/
def IsCaterpillar (T : UnrootedBinaryTree X) : Prop :=
  Fintype.card X ≤ 3 ∨ cherryCount T = 2

/-- **Fully loaded trees.** Let $T$ be an unrooted binary phylogenetic tree on a finite set $X$ of
$n$ taxa and $k$ a natural number. The tree $T$ is fully $k$-loaded when $X$ has a partition into
blocks such that every block is $X$ itself or the set of taxa on one side of an edge of $T$, every
block has $k - 1$ or $n \bmod (k-1)$ taxa, and at most one block does not have $k - 1$ taxa. Here
$k - 1$ is $0$ for $k = 0$, and $n \bmod 0 = n$.

Source: introduced here, for the fully $k$-loaded trees of [S. Kelk and R. Meuwese, *Sharp upper
and lower bounds on a restricted class of convex characters* (§4, p. 6)][kelk2021sharp], which
are defined there, for $k \ge 2$, as the trees obtained from a scaffold tree on
$\lceil n/(k-1) \rceil$ taxa by replacing every leaf by a subtree on $k - 1$ taxa, except possibly
one leaf, which is replaced by a subtree on $n \bmod (k-1)$ taxa. -/
def IsFullyLoaded (k : ℕ) (T : UnrootedBinaryTree X) : Prop :=
  ∃ P : Finpartition (Finset.univ : Finset X),
    (∀ A ∈ P.parts, A = Finset.univ ∨ A ∈ edgeSplits T) ∧
    (∀ A ∈ P.parts, A.card = k - 1 ∨ A.card = Fintype.card X % (k - 1)) ∧
    (P.parts.filter fun A => A.card ≠ k - 1).card ≤ 1

end Domains.Biology.Phylogenetics.ConvexCharacters
