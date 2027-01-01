/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.GeneralizedRobinsonFoulds
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.NormNum

/-!
# Tests of the generalized Robinson–Foulds distance

Values for trees with the same taxa, with overlapping taxa and with no common taxon, and the metric
axioms for three trees on different sets of taxa. The distance to an empty family, which is not the
set of clusters of a tree, is zero.
-/

namespace DomainsTest.Biology.Phylogenetics.GeneralizedRobinsonFoulds

open Domains.Biology.Phylogenetics.GeneralizedRobinsonFoulds
open Cslib.Bioinformatics.Phylogenetics.Splits (IsHierarchy)
open scoped symmDiff

private abbrev Clusters := Finset (Finset (Fin 3))

-- The trees with one leaf `0` and `1`, the cherry, the caterpillar and the star.
private def leaf₀ : Clusters := {{0}}
private def leaf₁ : Clusters := {{1}}
private def cherry : Clusters := {{0}, {1}, {0, 1}}
private def caterpillar : Clusters := {{0}, {1}, {2}, {1, 2}, {0, 1, 2}}
private def star : Clusters := {{0}, {1}, {2}, {0, 1, 2}}

private theorem isHierarchy_leaf₀ : IsHierarchy {0} leaf₀ := by unfold IsHierarchy; decide
private theorem isHierarchy_cherry : IsHierarchy {0, 1} cherry := by unfold IsHierarchy; decide
private theorem isHierarchy_star : IsHierarchy {0, 1, 2} star := by unfold IsHierarchy; decide

example : IsHierarchy {1} leaf₁ := by unfold IsHierarchy; decide
example : IsHierarchy {0, 1, 2} caterpillar := by unfold IsHierarchy; decide

-- The same sums over the rational numbers, which evaluate.
private def value (C₁ C₂ : Clusters) : ℚ :=
  (∑ x ∈ C₁, ∑ y ∈ C₂ \ C₁, ((x ∆ y).card : ℚ) / ((C₁ ∪ C₂).card * C₁.card)) +
    ∑ x ∈ C₁ \ C₂, ∑ y ∈ C₂, ((x ∆ y).card : ℚ) / ((C₁ ∪ C₂).card * C₂.card)

private theorem grfDist_eq_value (C₁ C₂ : Clusters) : grfDist C₁ C₂ = value C₁ C₂ := by
  simp [grfDist, value]

example : grfDist leaf₀ leaf₁ = 2 := by
  rw [grfDist_eq_value, show value leaf₀ leaf₁ = 2 by decide +kernel]
  norm_num

example : grfDist leaf₀ cherry = 1 := by
  rw [grfDist_eq_value, show value leaf₀ cherry = 1 by decide +kernel]
  norm_num

example : grfDist caterpillar star = 3 / 10 := by
  rw [grfDist_eq_value, show value caterpillar star = 3 / 10 by decide +kernel]
  norm_num

example : grfDist ∅ star = 0 := by
  rw [grfDist_eq_value, show value ∅ star = 0 by decide +kernel]
  norm_num

example : 0 < grfDist cherry star := by
  obtain ⟨hnonneg, hzero, -⟩ := grfDist_metric isHierarchy_cherry isHierarchy_star isHierarchy_star
  exact hnonneg.lt_of_ne fun h => absurd (hzero.1 h.symm) (by decide)

example : grfDist cherry star ≤ grfDist cherry leaf₀ + grfDist leaf₀ star :=
  (grfDist_metric isHierarchy_cherry isHierarchy_leaf₀ isHierarchy_star).2.2.2

end DomainsTest.Biology.Phylogenetics.GeneralizedRobinsonFoulds
