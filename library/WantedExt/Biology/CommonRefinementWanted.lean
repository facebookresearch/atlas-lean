/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Phylogenetics.Splits
public import Domains.Biology.Phylogenetics.AhoTreeCharacterization

/-! # The least resolved common refinement of rooted trees on a common leaf set -/

public section

open Cslib.Bioinformatics.Phylogenetics.Splits
open WantedExt.Biology.AhoTreeCharacterizationWanted (build)

namespace WantedExt.Biology.CommonRefinementWanted

/-- **Least resolved common refinement.** A rooted phylogenetic tree on a leaf set $L$ is
identified with its hierarchy of clusters, the leaf sets below its vertices, and a tree refines
another when its cluster system contains the other's. Let $T_1, \dots, T_k$ be trees on a common
leaf set $L$, with $k \ge 1$ and cluster systems $H_1, \dots, H_k$, and let $H$ be their union.
Then, first, the trees have a common refinement exactly when $H$ is a hierarchy; second, in that
case $H$ contains every $H_i$ and is contained in the cluster system of every common refinement,
so it is the cluster system of the least resolved one; third, that tree is least resolved, in
that removing from $H$ any cluster other than $L$ and the singletons, which is what contracting
an edge of the tree does, leaves the cluster system of a tree that is no longer a common
refinement; and fourth, $H$ is the output of the BUILD algorithm on the triplets displayed by the
$H_i$, with the number of leaves as the recursion budget.

At least one tree, $k \ge 1$, which the page's $T_1, \dots, T_k$ on a common leaf set presupposes
and the first part needs, is kept as a hypothesis: over no trees every hierarchy on $L$ is
vacuously a common refinement, while the empty union is no hierarchy.

Source: as stated on the repository page
`linear-time-common-refinement-of-rooted-trees-on-a-common-leaf-set.md` in
`common-refinement-of-rooted-trees` under
`graph/roadmap/Biology/phylogenetics/splits-and-quartets`, which credits [D. Schaller,
M. Hellmuth and P. F. Stadler, *A Simple Linear-Time Algorithm for the Common Refinement of
Rooted Phylogenetic Trees on a Common Leaf Set* (Section "Theory", the lemmas on the least
resolved common refinement and BUILD)][schaller2021commonrefinement] (not read; unverified). -/
public theorem_wanted isHierarchy_biUnion_iff_exists_common_refinement {α : Type*}
    [DecidableEq α] (L : Finset α) {k : ℕ} (hk : 0 < k) (Hs : Fin k → Finset (Finset α))
    (hHs : ∀ i, IsHierarchy L (Hs i)) :
    let H := Finset.univ.biUnion Hs
    ((∃ R : Finset (Finset α), IsHierarchy L R ∧ ∀ i, Hs i ⊆ R) ↔ IsHierarchy L H) ∧
      (IsHierarchy L H →
        (∀ i, Hs i ⊆ H) ∧
        (∀ R : Finset (Finset α), IsHierarchy L R → (∀ i, Hs i ⊆ R) → H ⊆ R) ∧
        (∀ C ∈ H, C ≠ L → (∀ x, C ≠ {x}) →
          IsHierarchy L (H.erase C) ∧ ¬ ∀ i, Hs i ⊆ H.erase C) ∧
        build L.card {t | ∃ i, DisplaysTriplet (Hs i) t} L = some H)

end WantedExt.Biology.CommonRefinementWanted
