/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.LabellableNetworks
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Network classes read off the covers of labellable networks

Francis, Marchei and Steel characterize several classes of labellable phylogenetic networks by
properties of their covers: tree-based networks by fully embedded partitions, with a bijection
between full embeddings and support trees and, for binary networks, a count of support trees
through the fences and crowns of a reduced cover; tree-child and tree-sibling networks by the
integers that appear once in the cover; normal networks, among tree-child ones, by backtracks;
and spinal networks by the number of sets inside each initial segment. The networks, labellings,
covers and classes are those of `Domains.Biology.Phylogenetics.LabellableNetworks`.

## Implementation notes

The statement is made for a labellable network together with a labelling produced by the
labelling procedure (`Network.IsLabelling`); it says nothing about a network that has no such
labelling.

## References

* [A. Francis, D. Marchei and M. Steel, *Phylogenetic network classes through the lens of
  expanding covers*][francis2023covers]
-/

@[expose] public section

namespace WantedExt.Biology.Phylogenetics.LabellableNetworkCoversWanted

open Domains.Biology.Phylogenetics.LabellableNetworks

/-- **Network classes read off the cover of a labellable network.** Let $N$ be a rooted
phylogenetic network on the leaves $1, \dots, n$ with finite vertex set $V$: a directed graph
without directed cycles or parallel arcs in which one vertex, the root, has no parent, every
other vertex has a parent, and the vertices without children are exactly the $n$ leaves,
labelled $1, \dots, n$, each with one parent; the remaining vertices may have any numbers of
parents and children, both $1$ or both larger than $1$ included. Let $N$ be labellable (no two
distinct vertices with children have the same set of children). Let $\ell$ be a labelling of
$N$: the leaf labelled $i$ gets $\ell = i$ and the other non-root vertices get
$n + 1, \dots, m$ with $m = |V| - 1$, one at a time, each label going to a vertex whose children
are all labelled and whose set of children labels is $\prec$-minimal among those of the vertices
not yet labelled whose children are all labelled. Here $A \prec B$, for finite sets $A$ and $B$
of natural numbers, means that $A$ is a proper subset of $B$, or that $B \setminus A$ is nonempty
and $\min(A \setminus B) < \min(B \setminus A)$. Let $\mathcal C$ be the cover of $N$, the
family of the sets of children labels of the vertices that have children. An integer is
once-appearing if it lies in exactly one set of $\mathcal C$ and repeated if it lies in at least
two. Then:

1. $N$ is tree-based (it has a support tree, a spanning tree made of its arcs, rooted at its
   root, whose leaves are its leaves) iff some partition $\pi$ of $\{1, \dots, m\}$ fully embeds
   in $\mathcal C$ (an injective map sends each block of $\pi$ to a set of $\mathcal C$ containing
   it, and $\pi$ has as many blocks as $\mathcal C$ has sets); and the support trees of $N$ are in
   bijection with the full embeddings, the pairs of such a partition and such a map.
2. If $N$ is binary (every vertex has at most two parents and at most two children) and
   tree-based, let $\mathcal C_1$ be any result of the singleton reduction of $\mathcal C$:
   repeatedly take a set that is a singleton $\{a\}$ whose integer $a$ lies in another set and
   delete $a$ from every other set, until no such singleton is left, keeping the sets apart even
   when two of them become equal. A fence of $\mathcal C_1$ is a collection of distinct
   two-element sets $\{a_0, a_1\}, \{a_1, a_2\}, \dots, \{a_t, a_{t+1}\}$, $t \ge 1$, of
   $\mathcal C_1$ in which $a_1, \dots, a_t$ each lie in exactly two sets of $\mathcal C_1$ and
   $a_0 \ne a_{t+1}$ each lie in exactly one, and $r(f) = t$ is its length; a crown is a
   collection of distinct two-element sets $\{a_0, a_1\}, \dots, \{a_{t-1}, a_t\}, \{a_t, a_0\}$,
   $t \ge 2$, of $\mathcal C_1$ whose integers each lie in exactly two sets of $\mathcal C_1$.
   With $\mathcal F$ the set of fences and $c$ the number of crowns, the number of support trees
   of $N$ is $2^c \prod_{f \in \mathcal F} (r(f) + 1)$, an empty product being $1$.
3. $N$ is tree-child (every vertex with a child has a child that is not a reticulation, a
   reticulation being a vertex with at least two parents) iff every set of $\mathcal C$ contains a
   once-appearing integer, and also iff every set of $\mathcal C$ that contains a repeated
   integer contains a once-appearing integer.
4. $N$ is tree-sibling (every reticulation shares a parent with a vertex that has exactly one
   parent) iff every repeated integer lies in some set of $\mathcal C$ that contains a
   once-appearing integer.
5. If $N$ is tree-child, then $N$ is normal (tree-child with no arc $u \to v$ bypassed by a
   longer directed path from $u$ to $v$) iff for every labelling order $C_1, \dots, C_k$ of
   $\mathcal C$ (a listing of the sets of $\mathcal C$, each once, in which every $C_i$ is
   contained in $\{1, \dots, n + i - 1\}$ and no set not among $C_1, \dots, C_{i-1}$ that is
   contained there is $\prec C_i$), in which $C_i$ is labelled $n + i$ for $i < k$, and every
   $x \in \{1, \dots, m\}$, no backtrack for $x$ contains a set containing $x$. A backtrack for
   $x$ is a nonempty list $S_1, \dots, S_t$ of sets of $\mathcal C$ such that the label of some
   set containing $x$ lies in $S_1$ and the label of $S_j$ lies in $S_{j+1}$ for $j < t$.
6. $N$ is spinal (some directed path from its root to a vertex without children passes through
   every vertex with a child) iff for each $i = 1, \dots, |\mathcal C|$ exactly $i$ sets of
   $\mathcal C$ are contained in $\{1, \dots, n + i - 1\}$.

The source states the bijection of item 1 for tree-based networks.

Source: [A. Francis, D. Marchei and M. Steel, *Phylogenetic network classes through the lens of
expanding covers* (Theorem 3.2, Corollary 3.3, Theorem 3.6, Theorem 4.1, Corollary 5.3,
Theorems 6.2, 6.3 and 8.1)][francis2023covers]. -/
theorem_wanted cover_characterizations {V : Type*} [Fintype V] (n : ℕ)
    (N : Network V) [DecidableRel N.G.Adj] (hN : N.IsNetwork n) (hlab : N.IsLabellable)
    (ℓ : V → ℕ) (hℓ : N.IsLabelling n ℓ) :
    ((N.IsTreeBased ↔
        ∃ π : Finpartition (Finset.Icc 1 (Fintype.card V - 1)), FullyEmbeds π (N.cover ℓ)) ∧
      Nonempty (N.SupportTree ≃ FullEmbedding (Fintype.card V - 1) (N.cover ℓ))) ∧
    (N.IsBinary → N.IsTreeBased → ∀ g, IsSingletonReduction (N.cover ℓ) g →
      Nat.card N.SupportTree =
        2 ^ (crowns (N.cover ℓ) g).card * ∏ f ∈ fences (N.cover ℓ) g, (fenceLength f + 1)) ∧
    ((N.IsTreeChild ↔ ∀ A ∈ N.cover ℓ, ∃ x ∈ A, occurrences (N.cover ℓ) x = 1) ∧
      (N.IsTreeChild ↔ ∀ A ∈ N.cover ℓ, (∃ x ∈ A, 2 ≤ occurrences (N.cover ℓ) x) →
        ∃ y ∈ A, occurrences (N.cover ℓ) y = 1)) ∧
    (N.IsTreeSibling ↔ ∀ x, 2 ≤ occurrences (N.cover ℓ) x →
      ∃ A ∈ N.cover ℓ, x ∈ A ∧ ∃ y ∈ A, occurrences (N.cover ℓ) y = 1) ∧
    (N.IsTreeChild → (N.IsNormal ↔
      ∀ L, IsLabellingOrder (Fintype.card V - 1) (N.cover ℓ) L →
        ∀ x ∈ Finset.Icc 1 (Fintype.card V - 1), ∀ S,
          IsBacktrack (Fintype.card V - 1) (N.cover ℓ) L x S → ∀ B ∈ S, x ∉ B)) ∧
    (N.IsSpinal ↔ ∀ i ∈ Finset.Icc 1 (N.cover ℓ).card,
      ((N.cover ℓ).filter (· ⊆ Finset.Icc 1 (n + i - 1))).card = i)

end WantedExt.Biology.Phylogenetics.LabellableNetworkCoversWanted
