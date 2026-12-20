/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.HierarchyPreservingOrder

/-!
# Tests for the hierarchy-preserving order

The first test is the source's Example 2.4 on the leaves $a, \dots, f$, written $0, \dots, 5$:
the tree $T$ with proper clusters $ab$, $cd$, $abcd$ lies below the tree $T'$ with proper clusters
$abcd$, $abcde$, through the map sending $ab$ and $cd$ to $abcd$ and $abcd$ to $abcde$, although
$T'$ does not refine $T$; so $T'$ does not lie below $T$. The other tests are on three leaves: the
two binary trees with cherries $\{0, 1\}$ and $\{1, 2\}$ are incomparable, and the tree with the
cherry $\{0, 1\}$ lies above the star tree but not below it, since a hierarchy-preserving map must
keep the strict inclusion $\{0, 1\} \subsetneq X$ strict.

## Main results

* `DomainsTest.Biology.Phylogenetics.HierarchyPreservingOrder.example_le`
* `DomainsTest.Biology.Phylogenetics.HierarchyPreservingOrder.not_example_le`
* `DomainsTest.Biology.Phylogenetics.HierarchyPreservingOrder.binary_incomparable`
* `DomainsTest.Biology.Phylogenetics.HierarchyPreservingOrder.star_lt_cherry`

## References

* [M. Hendriksen and A. Francis, *A partial order and cluster-similarity metric on rooted
  phylogenetic trees* (arXiv:1906.02411v2, Example 2.4 and Proposition 2.12)][hendriksen2019partial]
-/

@[expose] public section

namespace DomainsTest.Biology.Phylogenetics.HierarchyPreservingOrder

open Cslib.Bioinformatics.Phylogenetics.Splits (IsHierarchy)
open Domains.Biology.Phylogenetics.HierarchyPreservingOrder

/-- The tree $T$ of the source's Example 2.4, by its clusters: proper clusters $\{0, 1\}$,
$\{2, 3\}$ and $\{0, 1, 2, 3\}$. -/
def lower : Finset (Finset (Fin 6)) :=
  {Finset.univ, {0, 1, 2, 3}, {0, 1}, {2, 3}, {0}, {1}, {2}, {3}, {4}, {5}}

/-- The tree $T'$ of the source's Example 2.4, by its clusters: proper clusters
$\{0, 1, 2, 3\}$ and $\{0, 1, 2, 3, 4\}$. -/
def upper : Finset (Finset (Fin 6)) :=
  {Finset.univ, {0, 1, 2, 3, 4}, {0, 1, 2, 3}, {0}, {1}, {2}, {3}, {4}, {5}}

/-- The map of the source's Example 2.4: $\{0, 1\}$ and $\{2, 3\}$ go to $\{0, 1, 2, 3\}$, which
goes to $\{0, 1, 2, 3, 4\}$; every other set is fixed. -/
def exampleMap (A : Finset (Fin 6)) : Finset (Fin 6) :=
  if A = {0, 1} ∨ A = {2, 3} then {0, 1, 2, 3} else if A = {0, 1, 2, 3} then {0, 1, 2, 3, 4} else A

/-- Both cluster families of the example are hierarchies on the six leaves. -/
theorem lower_upper_isHierarchy :
    IsHierarchy Finset.univ lower ∧ IsHierarchy Finset.univ upper :=
  ⟨by unfold IsHierarchy lower; decide +kernel, by unfold IsHierarchy upper; decide +kernel⟩

/-- The tree $T$ lies below $T'$, through `exampleMap`, though not every cluster of $T$ is one of
$T'$. -/
theorem example_le : HierarchyPreservingLE lower upper ∧ ¬lower ⊆ upper :=
  ⟨⟨exampleMap, by unfold lower upper exampleMap; decide +kernel⟩,
    by unfold lower upper; decide +kernel⟩

/-- The tree $T'$ does not lie below $T$: the two trees differ, and the order is antisymmetric. -/
theorem not_example_le : ¬HierarchyPreservingLE upper lower := fun h =>
  absurd (isPartialOrder_hierarchyPreservingLE.antisymm _ _ example_le.1 h)
    (by unfold lower upper; decide +kernel)

/-- A family on three leaves holding the whole leaf set and a proper subset $P$ of it is not below
a family whose only member containing $P$ is the whole leaf set: both would have the whole leaf set
as image, although $P \subsetneq \{0, 1, 2\}$ requires a strict inclusion of images. -/
theorem not_le_of_only_univ {H H' : Finset (Finset (Fin 3))} {P : Finset (Fin 3)} (hP : P ∈ H)
    (hPu : P ⊂ Finset.univ) (huniv : Finset.univ ∈ H)
    (honly : ∀ C ∈ H', P ⊆ C → C = Finset.univ) : ¬HierarchyPreservingLE H H' := by
  rintro ⟨δ, hmaps, -, henv, hmono⟩
  have hP' : δ P = Finset.univ := honly _ (hmaps _ hP) (henv _ hP)
  have huniv' : δ Finset.univ = Finset.univ :=
    honly _ (hmaps _ huniv) (hPu.subset.trans (henv _ huniv))
  have hlt := hmono _ hP _ huniv hPu
  rw [hP', huniv'] at hlt
  exact hlt.ne rfl

/-- The binary trees on three leaves with cherries $\{0, 1\}$ and $\{1, 2\}$ are incomparable. -/
theorem binary_incomparable :
    ¬HierarchyPreservingLE ({Finset.univ, {0, 1}, {0}, {1}, {2}} : Finset (Finset (Fin 3)))
        {Finset.univ, {1, 2}, {0}, {1}, {2}} ∧
      ¬HierarchyPreservingLE ({Finset.univ, {1, 2}, {0}, {1}, {2}} : Finset (Finset (Fin 3)))
        {Finset.univ, {0, 1}, {0}, {1}, {2}} :=
  ⟨not_le_of_only_univ (P := {0, 1}) (by decide) (by decide) (by decide) (by decide),
    not_le_of_only_univ (P := {1, 2}) (by decide) (by decide) (by decide) (by decide)⟩

/-- The tree on three leaves with the cherry $\{0, 1\}$ lies above the star tree, and not below it:
the star tree's only cluster containing $\{0, 1\}$ is the whole leaf set. -/
theorem star_lt_cherry :
    HierarchyPreservingLE (insert Finset.univ ((Finset.univ : Finset (Fin 3)).image ({·})))
        {Finset.univ, {0, 1}, {0}, {1}, {2}} ∧
      ¬HierarchyPreservingLE ({Finset.univ, {0, 1}, {0}, {1}, {2}} : Finset (Finset (Fin 3)))
        (insert Finset.univ ((Finset.univ : Finset (Fin 3)).image ({·}))) :=
  ⟨(hierarchyPreservingLE_star ⟨0, Finset.mem_univ _⟩).2 _ (by unfold IsHierarchy; decide),
    not_le_of_only_univ (P := {0, 1}) (by decide) (by decide) (by decide) (by decide)⟩

end DomainsTest.Biology.Phylogenetics.HierarchyPreservingOrder
