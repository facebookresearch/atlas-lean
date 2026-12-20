/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.NNIDistanceDefs
public import Domains.Biology.Phylogenetics.ParsimonyAlignments

/-!
# For $k \ge 1$, $A_k$-alignments determine binary phylogenetic trees with at least $2k + 3$ leaves

This module states three targets about the binary characters of parsimony score $k$ on an unrooted
binary phylogenetic tree with $n$ leaves, its $A_k$-alignment: for $k \ge 1$ and $2k \le n$, the
number of these characters; for $k \ge 1$ and $n \ge 2k + 3$, that equality of $A_k$ is equivalent
to label-preserving isomorphism; and, for $k \ge 2$, when two trees one nearest neighbour
interchange apart have the same $A_k$. They follow the preprint of Wilde and Fischer listed below
(not read; unverified).
The parsimony score, the $A_k$-alignments and the pending-subtree score are in
`Domains.Biology.Phylogenetics.ParsimonyAlignments`, and nearest neighbour interchanges in the
namespace `MetaMathlibExt.Complexity.NPComplete.NNIDistance` of
`CSLibExt.Complexity.NPComplete.NNIDistanceDefs`.

## References

* [M. Wilde and M. Fischer, *A complete characterization of pairs of binary phylogenetic trees with
  identical $A_k$-alignments* (§2.2, Theorem 3 and Proposition 3; §3.1, Theorem
  5)][wilde2025characterization] (not read; unverified).
-/

@[expose] public section

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Domains.Biology.Phylogenetics.ParsimonyAlignments
open MetaMathlibExt.Complexity.NPComplete.NNIDistance (nniSwap)

namespace WantedExt.Biology.Phylogenetics.ParsimonyAlignmentsWanted

/-- **For $k \ge 1$, $A_k$-alignments determine binary phylogenetic trees with at least $2k + 3$
leaves.** Let $X$ be a finite taxon set with $n$ elements. For an unrooted binary phylogenetic tree
$T$ on $X$, let $A_k(T)$ be the set of binary characters
$f : X \to \{\mathrm{false}, \mathrm{true}\}$ whose parsimony score $l(f, T)$ (the least number of
edges whose ends get different states, over all assignments of states to the vertices that agree
with $f$ at the leaves) is $k$.

(1) For every $k \ge 1$ with $2k \le n$ and every $T$,

$$|A_k(T)| = \frac{2n - 3k}{k}\binom{n - k - 1}{k - 1}\, 2^k,$$

that is, $k\,|A_k(T)| = (2n - 3k)\binom{n - k - 1}{k - 1} 2^k$; this does not depend on the shape
of $T$.

(2) For every $k \ge 1$, if $n \ge 2k + 3$, then two trees $T$ and $\widetilde T$ on $X$ are
isomorphic, through an isomorphism that fixes every leaf label, if and only if
$A_k(T) = A_k(\widetilde T)$.

(3) Let $\{u, v\}$ be an inner edge of $T$, that is, an edge neither of whose ends is a leaf; let
$b \ne v$ be a neighbour of $u$ and $c \ne u$ a neighbour of $v$; and let $\widetilde T$ be a tree
isomorphic, through an isomorphism that fixes every leaf label, to the tree obtained from $T$ by
the nearest neighbour interchange that exchanges the subtree at $b$ with the subtree at $c$ (the
edges $\{u, b\}$ and $\{v, c\}$ are replaced by $\{u, c\}$ and $\{v, b\}$). Let $s$ be the sum,
over the four subtrees hanging from $u$ and $v$ away from the edge, of
$\lfloor (n_i - 1)/2 \rfloor$, where $n_i$ is the number of leaves of the $i$-th subtree. Then for
every $k \ge 2$, $A_k(T) = A_k(\widetilde T)$ if and only if $s < k - 2$.

Source claims: the preprint of Wilde and Fischer also recalls that $l(f, T)$ is the largest number
of pairwise edge-disjoint paths in $T$ that join a leaf in state $\mathrm{false}$ to a leaf in state
$\mathrm{true}$ (§2.2, Proposition 1, p. 5, which it credits to Semple and Steel, Corollary 5.1.8)
(not read; unverified).

Source: [M. Wilde and M. Fischer, *A complete characterization of pairs of binary phylogenetic
trees with identical $A_k$-alignments* (§2.2, Theorem 3, which it credits to earlier work,
Proposition 3, stated there for $k \ge 2$ and $n \ge 4$, which it credits to earlier work; §3.1,
Theorem 5)][wilde2025characterization] (not read; unverified). -/
theorem_wanted ak_alignments_determine_binary_trees {X : Type} [Fintype X] :
    (∀ (T : UnrootedBinaryTree X) (k : ℕ), 1 ≤ k → 2 * k ≤ Fintype.card X →
      k * (alignment T k).card =
        (2 * Fintype.card X - 3 * k) * (Fintype.card X - k - 1).choose (k - 1) * 2 ^ k) ∧
    (∀ (T T' : UnrootedBinaryTree X) (k : ℕ), 1 ≤ k → 2 * k + 3 ≤ Fintype.card X →
      (T.Iso T' ↔ alignment T k = alignment T' k)) ∧
    (∀ (T T' : UnrootedBinaryTree X) (u v b c : T.V), T.G.Adj u v → T.G.degree u ≠ 1 →
      T.G.degree v ≠ 1 → T.G.Adj u b → b ≠ v → T.G.Adj v c → c ≠ u →
      (∃ φ : nniSwap T.G u v b c ≃g T'.G, ∀ x, φ (T.label x) = T'.label x) →
      ∀ k : ℕ, 2 ≤ k → (alignment T k = alignment T' k ↔ nniPendingScore T u v + 2 < k))

end WantedExt.Biology.Phylogenetics.ParsimonyAlignmentsWanted
