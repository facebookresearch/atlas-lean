/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.LowIndependenceDenseSubset

open Filter MathlibExt.GraphTheory.LowIndependenceDenseSubsetErdosProblem801Wanted

/-- With every small induced subgraph strictly below the edge threshold, an independent
set can reach the floor of the square root. -/
example : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
    (∀ S : Finset (Fin n), S.card ≤ Nat.sqrt n →
      ((G.induce (S : Set (Fin n))).edgeSet.ncard : ℝ) < c * Real.sqrt n * Real.log n) →
    ∃ I : Finset (Fin n), G.IsIndepSet (I : Set (Fin n)) ∧ Nat.sqrt n ≤ I.card := by
  obtain ⟨c, hc, h⟩ := lowIndependenceDenseSmallSet_holds
  refine ⟨c, hc, ?_⟩
  filter_upwards [h] with n hn G hs
  by_contra! hi
  obtain ⟨S, hS, he⟩ := hn G hi
  exact (hs S hS).not_ge he
