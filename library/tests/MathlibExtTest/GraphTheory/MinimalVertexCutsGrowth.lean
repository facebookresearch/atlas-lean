/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.MinimalVertexCutsGrowth

open MathlibExt.GraphTheory.MinimalVertexCutsGrowthErdosProblem150Wanted

-- The empty and the one-vertex graph remain preconnected after every deletion.
example {V : Type} [Subsingleton V] (G : SimpleGraph V) (T : Set V) : ¬ IsMinimalCut G T :=
  fun h => h.1 SimpleGraph.Preconnected.of_subsingleton

-- A disconnected graph has exactly one minimal cut, even when it has many components.
example {V : Type} (G : SimpleGraph V) (hG : ¬ G.Preconnected) :
    {T | IsMinimalCut G T}.ncard = 1 := by
  have hd : ¬ (G.induce (∅ : Set V)ᶜ).Preconnected := by
    rw [Set.compl_empty, G.induceUnivIso.preconnected_iff]
    exact hG
  have h : {T | IsMinimalCut G T} = {∅} := by
    ext T
    constructor
    · intro ht
      exact Set.eq_empty_of_forall_notMem fun x hx =>
        hd (ht.2 ∅ ⟨Set.empty_subset T, fun hs => hs hx⟩)
    · rintro (rfl : T = ∅)
      exact ⟨hd, fun S hs => (hs.2 (Set.empty_subset S)).elim⟩
  rw [h, Set.ncard_singleton]

example : ∃ α : ℝ, α < 2 ∧ Filter.Tendsto
    (fun n : ℕ => (maxMinimalCuts n : ℝ) ^ (1 / (n : ℝ))) Filter.atTop (nhds α) :=
  minimalCutsExponentialRateBelowTwo_holds
