/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Phylogenetics.Splits
public import MathlibExt.Combinatorics.Enumerative.UnrootedBinaryTreeCount

/-!
# BHV connection spaces linking tree spaces with different numbers of taxa

Fix an unrooted binary *start tree* `T_s` on the leaves `Fin n` and a *connection step* `ℓ ≥ 1`. The
*BHV connection cluster* consists of the binary trees on the `n + ℓ` leaves `Fin (n + ℓ)` (the old
leaves `Fin.castAdd ℓ i` and `ℓ` new ones) obtained from `T_s` by attaching the new leaves to
arbitrary edges. In terms of splits, these are the binary trees whose splits, restricted to the old
leaves, are exactly the splits of `T_s` (`IsConnectionTree`). The *BHV connection space* is the
union of the orthants of the BHV space on `n + ℓ` leaves of the trees of the cluster, with their
faces, and its *connection graph* has the nontrivial splits (both sides of at least two leaves)
occurring in trees of the cluster as vertices. This module states the size of the cluster and that
every pairwise compatible set of such splits spans one orthant of the connection space. Trees are
MathlibExt's `UnrootedBinaryTree`, counted up to label-preserving isomorphism, and splits are
CSLibExt's `edgeSplits` (both sides of every edge) with `Compatible`.

## Main definitions

* `IsConnectionTree`, `clusterSize`, `IsConnectionSplit`.

## Main statements

* `bhvConnectionSpace`.

## References

* Y. Ren, S. Zha, J. Bi, J. A. Sanchez, C. Monical, M. Delcourt, R. K. Guzman and R. Davidson,
  "A combinatorial method for connecting BHV spaces representing different numbers of taxa",
  arXiv:1708.02626, Definitions 2–4, Theorem 2.1 and Corollary 2.4.
* G. Grindstaff and M. Owen, "Representations of partial leaf sets in phylogenetic tree space",
  *SIAM Journal on Applied Algebra and Geometry* 3 (2019), 691–720,
  https://doi.org/10.1137/18M1235855; arXiv:1807.04235, Lemma 3.7 and the proof of
  Proposition 3.6.
-/

@[expose] public section

namespace WantedExt.Biology.BHVConnectionSpaceWanted

open Cslib.Bioinformatics.Phylogenetics.Splits MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open scoped Nat

noncomputable section

variable {n ℓ : ℕ}

/-- The restriction of a side `C` of a split on the leaves `Fin (n + ℓ)` to the old leaves
`Fin n`, embedded by `Fin.castAdd ℓ`.

Source: G. Grindstaff and M. Owen, "Representations of partial leaf sets in phylogenetic tree
space", *SIAM Journal on Applied Algebra and Geometry* 3 (2019), 691–720,
https://doi.org/10.1137/18M1235855; arXiv:1807.04235, Section 2 (the restriction map on
splits). -/
def restrictSide (C : Finset (Fin (n + ℓ))) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ Fin.castAdd ℓ i ∈ C

/-- The splits that a split system on `Fin (n + ℓ)` induces on the old leaves: the restrictions of
its sides that are nonempty and proper. For the edge splits of a tree, these are the edge splits
of the tree obtained by deleting the new leaves and suppressing degree-two vertices.

Source: G. Grindstaff and M. Owen, "Representations of partial leaf sets in phylogenetic tree
space", *SIAM Journal on Applied Algebra and Geometry* 3 (2019), 691–720,
https://doi.org/10.1137/18M1235855; arXiv:1807.04235, Section 2 (the tree dimensionality
reduction map). -/
def restrictSplits (S : Finset (Finset (Fin (n + ℓ)))) : Finset (Finset (Fin n)) :=
  (S.image restrictSide).filter fun D ↦ D.Nonempty ∧ D ≠ Finset.univ

/-- A binary tree `T` on `Fin (n + ℓ)` belongs to the **BHV connection cluster** of the start tree
`T_s` on `Fin n`: it is obtained from `T_s` by attaching the `ℓ` new leaves to arbitrary edges
(including leaf edges and edges created by earlier attachments). Equivalently, deleting the new
leaves from `T` gives `T_s`, which is what the definition says: the splits of `T` restricted to the
old leaves are exactly the splits of `T_s`.

Source: Y. Ren, S. Zha, J. Bi, J. A. Sanchez, C. Monical, M. Delcourt, R. K. Guzman and
R. Davidson, "A combinatorial method for connecting BHV spaces representing different numbers of
taxa", arXiv:1708.02626, Definition 2; G. Grindstaff and M. Owen, "Representations of partial
leaf sets in phylogenetic tree space", *SIAM Journal on Applied Algebra and Geometry* 3 (2019),
691–720, https://doi.org/10.1137/18M1235855, Lemma 3.7. -/
def IsConnectionTree (Ts : UnrootedBinaryTree (Fin n)) (T : UnrootedBinaryTree (Fin (n + ℓ))) :
    Prop :=
  restrictSplits (edgeSplits T) = edgeSplits Ts

/-- The size `|C_{T_s,n,ℓ}|` of the BHV connection cluster: the number of trees of the cluster
up to label-preserving isomorphism.

Source: Y. Ren, S. Zha, J. Bi, J. A. Sanchez, C. Monical, M. Delcourt, R. K. Guzman and
R. Davidson, "A combinatorial method for connecting BHV spaces representing different numbers of
taxa", arXiv:1708.02626, Definition 2 and Theorem 2.1. -/
def clusterSize (Ts : UnrootedBinaryTree (Fin n)) (ℓ : ℕ) : ℕ :=
  Nat.card (Quot fun T₁ T₂ : {T : UnrootedBinaryTree (Fin (n + ℓ)) // IsConnectionTree Ts T} ↦
    T₁.1.Iso T₂.1)

/-- `C` is a side of a vertex of the **BHV connection graph** of `T_s` with step `ℓ`: a split
`C | Cᶜ` with both sides of at least two leaves (a one-dimensional orthant of the connection
space) that is an edge split of some tree of the connection cluster.

Source: Y. Ren, S. Zha, J. Bi, J. A. Sanchez, C. Monical, M. Delcourt, R. K. Guzman and
R. Davidson, "A combinatorial method for connecting BHV spaces representing different numbers of
taxa", arXiv:1708.02626, Definitions 3 and 4. -/
def IsConnectionSplit (Ts : UnrootedBinaryTree (Fin n)) (C : Finset (Fin (n + ℓ))) : Prop :=
  2 ≤ C.card ∧ 2 ≤ Cᶜ.card ∧
    ∃ T : UnrootedBinaryTree (Fin (n + ℓ)), IsConnectionTree Ts T ∧ C ∈ edgeSplits T

/-- **BHV connection spaces.** Let $T_s$ be an unrooted binary tree on $n \ge 3$ leaves and
$\ell \ge 1$ a connection step.

1. The BHV connection cluster has
   $|C_{T_s,n,\ell}| = (2(n+\ell)-5)!!/(2n-5)!!$ trees.
2. Every set $P$ of pairwise compatible splits that are vertices of the connection graph
   (`IsConnectionSplit`) spans an orthant of the connection space $S_{T_s,n,\ell}$ of dimension the
   number of distinct unordered splits represented by $P$: some tree of the cluster has all of them
   among its splits, so these distinct splits are the coordinates of a face of that tree's orthant.
   Two complementary sides in $P$ represent one split. In particular the distinct splits represented
   by $P$ form a clique of the connection graph, whose edges join compatible splits.

Sources: Y. Ren, S. Zha, J. Bi, J. A. Sanchez, C. Monical, M. Delcourt, R. K. Guzman and
R. Davidson, "A combinatorial method for connecting BHV spaces representing different numbers of
taxa", arXiv:1708.02626, Theorem 2.1 and Corollary 2.4; G. Grindstaff and M. Owen,
"Representations of partial leaf sets in phylogenetic tree space", *SIAM Journal on Applied
Algebra and Geometry* 3 (2019), 691–720, https://doi.org/10.1137/18M1235855; arXiv:1807.04235,
Lemma 3.7 and the proof of Proposition 3.6. -/
public theorem_wanted bhvConnectionSpace (n ℓ : ℕ) (hn : 3 ≤ n) (hℓ : 1 ≤ ℓ)
    (Ts : UnrootedBinaryTree (Fin n)) :
    (clusterSize Ts ℓ : ℚ) = ((2 * (n + ℓ) - 5)‼ : ℚ) / ((2 * n - 5)‼ : ℚ) ∧
      ∀ P : Finset (Finset (Fin (n + ℓ))), (∀ C ∈ P, IsConnectionSplit Ts C) →
        (∀ C ∈ P, ∀ D ∈ P, Compatible C D) →
          ∃ T : UnrootedBinaryTree (Fin (n + ℓ)), IsConnectionTree Ts T ∧ P ⊆ edgeSplits T

end

end WantedExt.Biology.BHVConnectionSpaceWanted
