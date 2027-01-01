/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.GameTheory.WeakExcludability

/-!
# Tests for weak excludability

* For every vector payoff on finite action sets, with player 2 having an action, the empty set is
  weakly excludable by player 2: the points at distance at least $\delta$ from it form the whole
  space.
* A point lies at distance at least $\delta$ from a single point $w$ exactly when its extended
  distance to $w$ is at least $\delta$.

The first example assumes finite action sets and an action of player 2.
-/

namespace CSLibExtTest.GameTheory.WeakExcludability

open Cslib.GameTheory.WeakApproachability

/-- With player 2 having an action, the empty set is weakly excludable by player 2. -/
example {A B : Type*} [Fintype A] [Fintype B] [Inhabited B] {k : ℕ}
    (g : A × B → EuclideanSpace ℝ (Fin k)) : IsWeaklyExcludableByPlayerTwo g ∅ := by
  rw [isWeaklyExcludableByPlayerTwo_iff]
  refine ⟨isClosed_empty, 1, one_pos, fun ε _ ↦ ⟨0, fun n _ ↦ ⟨fun _ _ ↦ PMF.pure default,
    fun σ ↦ ?_⟩⟩⟩
  rw [farSet_empty, expectedDistance_eq]
  simp [Metric.infEDist_zero_of_mem (Set.mem_univ _)]

/-- The points at distance at least $\delta$ from a single point. -/
example {k : ℕ} (w z : EuclideanSpace ℝ (Fin k)) (δ : ℝ) :
    z ∈ farSet {w} δ ↔ ENNReal.ofReal δ ≤ edist z w := by
  rw [mem_farSet, Metric.infEDist_singleton]

end CSLibExtTest.GameTheory.WeakExcludability
