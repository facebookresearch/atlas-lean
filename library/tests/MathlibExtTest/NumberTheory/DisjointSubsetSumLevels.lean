/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DisjointSubsetSumLevels

/-!
# Tests for disjoint subset-sum levels

Equal sums at the same level are allowed, but the equality `1 + 2 = 3` crosses two levels.
-/

open MathlibExt.NumberTheory.DisjointSubsetSumLevelsErdosProblem874Wanted

example : HasDisjointSubsetSumLevels ∅ := by
  intro S hS T _ hne
  exact (hne.ne_empty (Finset.subset_empty.mp hS)).elim

example : HasDisjointSubsetSumLevels ({5, 6, 7, 8} : Finset ℕ) := by
  let A : Finset ℕ := {5, 6, 7, 8}
  have h : ∀ S ∈ A.powerset, ∀ T ∈ A.powerset, S.card ≠ T.card → ∑ a ∈ S, a ≠ ∑ a ∈ T, a :=
    by decide
  intro S hS T hT _ _
  exact h _ (Finset.mem_powerset.mpr hS) _ (Finset.mem_powerset.mpr hT)

example : ¬ HasDisjointSubsetSumLevels {1, 2, 3} := by
  intro h
  exact h {1, 2} (by decide) {3} (by decide) (by decide) (by decide) (by decide) (by decide)

example (ε : ℝ) (hε : 0 < ε) : ∀ᶠ N : ℕ in Filter.atTop,
    ∀ A ⊆ Finset.Icc 1 N, HasDisjointSubsetSumLevels A → (A.card : ℝ) ≤ (2 + ε) * Real.sqrt N :=
  (disjointSubsetSumLevelsAsymptotic_holds ε hε).mono fun _ h => h.2
