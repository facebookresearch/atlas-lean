/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.HierarchyPreservingOrder
public import MathlibExt.Combinatorics.Enumerative.UnrootedBinaryTreeCount

/-!
# Binary trees and bindings in the hierarchy-preserving order

For the hierarchy-preserving order $\le_{\rm HP}$ on rooted phylogenetic trees
(`Domains.Biology.Phylogenetics.HierarchyPreservingOrder.HierarchyPreservingLE`), Hendriksen and
Francis show that the maximal trees are exactly the binary trees. They also show that merging two
inclusion-maximal subclusters of a cluster into one new cluster, a binding, gives a tree strictly
between a tree $T$ and a tree $T'$ above it whenever the maximal hierarchy-preserving map from $T$
to $T'$ sends the two subclusters to one cluster that also contains a third subcluster. This
module states both targets.

## Main results

* `isBinaryHierarchy_iff_forall_hierarchyPreservingLE`: a rooted phylogenetic tree is maximal for
  $\le_{\rm HP}$ exactly when it is binary.
* `binding_strictly_between`: the binding at the union of two subclusters with a common image
  containing a third lies strictly between the two trees.

## Implementation notes

* The source calls a tree binary when its vertices other than the leaves and the root have degree
  $3$; its proof of Proposition 2.12 uses that every cluster with at least two leaves, $X$
  included, has exactly two inclusion-maximal subclusters, so that the root has two children when
  $X$ has at least two leaves. That is the reading taken here, through
  `MathlibExt.Biology.Phylogenetics.UnrootedTreeCount.IsBinaryHierarchy`: every member with at
  least two elements is the union of two disjoint members. A single leaf, $X = \{x\}$ with
  $H = \{\{x\}\}$, counts as binary.
* A binding is written out for two subclusters, the case that Theorem 2.11 uses; the source's
  Definition 2.8 allows any number $m \ge 2$ of subclusters.

## References

* [M. Hendriksen and A. Francis, *A partial order and cluster-similarity metric on rooted
  phylogenetic trees* (arXiv:1906.02411v2, Section 2)][hendriksen2019partial]
-/

@[expose] public section

namespace WantedExt.Biology.HierarchyPreservingOrderWanted

open Cslib.Bioinformatics.Phylogenetics.Splits (IsHierarchy)
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount (IsBinaryHierarchy)
open Domains.Biology.Phylogenetics.HierarchyPreservingOrder (HierarchyPreservingLE)

variable {α : Type*} [DecidableEq α]

/-- **The maximal rooted phylogenetic trees are the binary trees.** Let $H$ be a hierarchy on a
finite set $X$ of leaves, the cluster family $H(T)$ of a rooted phylogenetic tree $T$ on $X$. Then
$T$ is maximal for the hierarchy-preserving order $\le_{\rm HP}$ (`HierarchyPreservingLE`) among
the rooted phylogenetic trees on $X$, meaning that every hierarchy $H'$ on $X$ with
$H \le_{\rm HP} H'$ equals $H$, exactly when $T$ is binary: every member of $H$ with at least two
elements is the union of two disjoint members of $H$ (`IsBinaryHierarchy`), so that every vertex
of $T$ other than a leaf has exactly two children. In particular, when $T$ and $T'$ are both
binary, a hierarchy-preserving map from $H(T)$ to $H(T')$ forces $T = T'$.

Source: [M. Hendriksen and A. Francis, *A partial order and cluster-similarity metric on rooted
phylogenetic trees* (arXiv:1906.02411v2, Proposition 2.12 and its proof, pp.
7–8)][hendriksen2019partial]. -/
theorem_wanted isBinaryHierarchy_iff_forall_hierarchyPreservingLE {X : Finset α}
    {H : Finset (Finset α)} (hH : IsHierarchy X H) :
    IsBinaryHierarchy X H ↔
      ∀ H' : Finset (Finset α), IsHierarchy X H' → HierarchyPreservingLE H H' → H' = H

/-- **A binding lies strictly between a tree and a tree above it.** Let $H$ and $H'$ be hierarchies
on a finite set $X$ of leaves, the cluster families of rooted phylogenetic trees $T$ and $T'$ on
$X$. Let $\delta$ be a maximal hierarchy-preserving map from $H$ to $H'$: it sends each member of
$H$ to a member of $H'$, fixes every singleton of $H$, satisfies $A \subseteq \delta(A)$ for
$A \in H$ and $\delta(A) \subsetneq \delta(B)$ for $A, B \in H$ with $A \subsetneq B$, and every
hierarchy-preserving map $\varphi$ from $H$ to $H'$ with $\delta(E) \subseteq \varphi(E)$ for all
$E \in H$ agrees with $\delta$ on $H$; in particular $T \le_{\rm HP} T'$
(`HierarchyPreservingLE`). Let $A$, $B$ and $C$ be three distinct inclusion-maximal subclusters of
a cluster $D \in H$, that is, members $E$ of $H$ with $E \subsetneq D$ such that no member $F$ of
$H$ satisfies $E \subsetneq F \subsetneq D$, and suppose that $\delta(A) = \delta(B)$ and
$A \cup B \cup C \subseteq \delta(A)$. Let $H_b$ be the binding of $T$ at $A \cup B$, the cluster
family of the tree $T^D_{A \cup B}$: it is obtained from $H$ by removing those of $A$ and $B$ that
have at least two elements and adding $A \cup B$. Then $H_b$ is a hierarchy on $X$, and
$T <_{\rm HP} T^D_{A \cup B} <_{\rm HP} T'$: $H \le_{\rm HP} H_b$ with $H \ne H_b$, and
$H_b \le_{\rm HP} H'$ with $H_b \ne H'$.

Source: [M. Hendriksen and A. Francis, *A partial order and cluster-similarity metric on rooted
phylogenetic trees* (arXiv:1906.02411v2, the maximal maps, p. 3, Definition 2.8, pp. 5–6,
Lemma 2.10, pp. 6–7, and Theorem 2.11, p. 7)][hendriksen2019partial]. -/
theorem_wanted binding_strictly_between {X : Finset α} {H H' : Finset (Finset α)}
    (hH : IsHierarchy X H) (hH' : IsHierarchy X H') {δ : Finset α → Finset α}
    (hδ : (∀ A ∈ H, δ A ∈ H') ∧ (∀ x, {x} ∈ H → δ {x} = {x}) ∧ (∀ A ∈ H, A ⊆ δ A) ∧
      ∀ A ∈ H, ∀ B ∈ H, A ⊂ B → δ A ⊂ δ B)
    (hmax : ∀ φ : Finset α → Finset α, (∀ A ∈ H, φ A ∈ H') → (∀ x, {x} ∈ H → φ {x} = {x}) →
      (∀ A ∈ H, A ⊆ φ A) → (∀ A ∈ H, ∀ B ∈ H, A ⊂ B → φ A ⊂ φ B) →
        (∀ E ∈ H, δ E ⊆ φ E) → ∀ E ∈ H, φ E = δ E)
    {A B C D : Finset α} (hD : D ∈ H)
    (hA : A ∈ H ∧ A ⊂ D ∧ ∀ E ∈ H, A ⊂ E → ¬E ⊂ D)
    (hB : B ∈ H ∧ B ⊂ D ∧ ∀ E ∈ H, B ⊂ E → ¬E ⊂ D)
    (hC : C ∈ H ∧ C ⊂ D ∧ ∀ E ∈ H, C ⊂ E → ¬E ⊂ D)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) (hδAB : δ A = δ B)
    (hABC : A ∪ B ∪ C ⊆ δ A) :
    let Hb := insert (A ∪ B) (H.filter fun E => ¬((E = A ∨ E = B) ∧ 1 < E.card))
    IsHierarchy X Hb ∧ (HierarchyPreservingLE H Hb ∧ H ≠ Hb) ∧
      (HierarchyPreservingLE Hb H' ∧ Hb ≠ H')

end WantedExt.Biology.HierarchyPreservingOrderWanted
