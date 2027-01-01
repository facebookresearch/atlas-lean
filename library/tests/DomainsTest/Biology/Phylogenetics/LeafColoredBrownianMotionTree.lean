/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.LeafColoredBrownianMotionTree

/-!
# Tests for vertex-regular derived graphs of leaf-colored BMT models

The tree on the non-root leaves $\{0, 1, 2\}$ with clusters $\{0, 1, 2\}$, $\{0, 1\}$ and the
singletons: leaves $0$ and $1$ share the parent $\{0, 1\}$, and the parent of $2$ is $\{0, 1, 2\}$.

* Coloring $0$ and $1$ alike and $2$ differently, with distinct internal colors, gives a
  vertex-regular derived graph.
* Coloring $0$ and $2$ alike and $1$ differently does not: the edges $\{0, 1\}$ and $\{2, 1\}$ get
  the colors of the distinct internal nodes $\{0, 1\}$ and $\{0, 1, 2\}$.
-/

namespace DomainsTest.Biology.Phylogenetics.LeafColoredBrownianMotionTree

open Finset Cslib.Bioinformatics.Phylogenetics.Splits
  Domains.Biology.Phylogenetics.PhylosymmetricAlgebra
  Domains.Biology.Phylogenetics.LeafColoredBrownianMotionTree

/-- The clusters of the tree $((0, 1), 2)$ on the non-root leaves. -/
def clusters : Finset (Finset (Fin 3)) := {univ, {0, 1}, {0}, {1}, {2}}

theorem isHierarchy_clusters : IsHierarchy univ clusters := by
  unfold IsHierarchy clusters
  decide

/-- Leaves $0$ and $1$ get color $0$, leaf $2$ gets color $1$. -/
def siblingColor (i : Fin 3) : ℕ := if i = 2 then 1 else 0

/-- Leaves $0$ and $2$ get color $0$, leaf $1$ gets color $1$. -/
def cousinColor (i : Fin 3) : ℕ := if i = 1 then 1 else 0

/-- Coloring the sibling leaves $0$ and $1$ alike gives a vertex-regular derived graph. -/
theorem vertexRegular_siblings :
    ∀ i ∈ (univ : Finset (Fin 3)), ∀ j ∈ (univ : Finset (Fin 3)), ∀ k ∈ (univ : Finset (Fin 3)),
      i ≠ j → siblingColor i = siblingColor j → k ≠ i → k ≠ j →
        id (mrca clusters i k) = id (mrca clusters j k) :=
  (vertexRegular_iff_eq_parent isHierarchy_clusters siblingColor id (Set.injOn_id _)).2
    (by unfold clusters siblingColor; decide)

/-- Coloring the leaves $0$ and $2$ alike, which have different parents, does not give a
vertex-regular derived graph. -/
theorem not_vertexRegular_cousins :
    ¬ ∀ i ∈ (univ : Finset (Fin 3)), ∀ j ∈ (univ : Finset (Fin 3)), ∀ k ∈ (univ : Finset (Fin 3)),
      i ≠ j → cousinColor i = cousinColor j → k ≠ i → k ≠ j →
        id (mrca clusters i k) = id (mrca clusters j k) := by
  rw [vertexRegular_iff_eq_parent isHierarchy_clusters cousinColor id (Set.injOn_id _)]
  unfold clusters cousinColor
  decide

end DomainsTest.Biology.Phylogenetics.LeafColoredBrownianMotionTree
