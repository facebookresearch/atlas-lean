/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GraphTheory.CriticalGraphBipartiteDistanceErdosProblem744CriticalBipartiteDistanceTendsToInfinityRefuted

open Filter
open MathlibExt.GraphTheory.CriticalGraphBipartiteDistanceErdosProblem744Wanted

-- The main question of Erdős Problem 744 has a negative answer.
example : ¬ criticalBipartiteDistanceTendsToInfinity :=
  criticalBipartiteDistanceTendsToInfinity_refuted

-- Beyond every threshold there are a `k` and a deletion budget that infinitely many orders `n`
-- violate with some `k`-critical graph.
example (K : ℕ) : ∃ k, K ≤ k ∧ ∃ M : ℕ, ∃ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
    IsCritical G k ∧ ∃ c : Fin n → Bool, monochromaticPairs G c < 2 * M := by
  by_contra h
  apply criticalBipartiteDistanceTendsToInfinity_refuted
  refine ⟨K, fun k hk M ↦ ?_⟩
  have h' : ¬ ∃ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
      IsCritical G k ∧ ∃ c : Fin n → Bool, monochromaticPairs G c < 2 * M :=
    fun hf ↦ h ⟨k, hk, M, hf⟩
  rw [not_frequently] at h'
  filter_upwards [h'] with n hn G hG c
  by_contra hlt
  exact hn ⟨G, hG, c, by omega⟩

-- In particular the threshold `K = 0` fails: some `k` and `M` are violated for arbitrarily large
-- orders.
example : ¬ ∀ k M : ℕ, ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
    IsCritical G k → ∀ c : Fin n → Bool, 2 * M ≤ monochromaticPairs G c :=
  fun h ↦ criticalBipartiteDistanceTendsToInfinity_refuted ⟨0, fun k _ M ↦ h k M⟩
