/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.GameTheory.WeakApproachability

/-!
# Tests for weak approachability

For every vector payoff on finite action sets, the whole space is weakly approachable by each
player who has an action. For finite nonempty action sets and every vector payoff, the empty set is
weakly approachable by neither player, for instance with two actions for each player and the payoff
that records both actions in $\mathbb{R}^2$.
-/

namespace CSLibExtTest.GameTheory.WeakApproachability

open Cslib.GameTheory.WeakApproachability

/-- Every expected distance to the whole space is zero. -/
private theorem expectedDistance_univ {A B : Type*} [Fintype A] [Fintype B] {k n : ℕ}
    (g : A × B → EuclideanSpace ℝ (Fin k)) (σ : Strategy A B A n) (τ : Strategy A B B n) :
    expectedDistance g Set.univ σ τ = 0 := by
  rw [expectedDistance_eq]
  simp [Metric.infEDist_zero_of_mem (Set.mem_univ _)]

/-- For every vector payoff on finite action sets, with player 1 having an action, the whole space
is weakly approachable by player 1. -/
theorem univ_isWeaklyApproachableByPlayerOne {A B : Type*} [Fintype A] [Fintype B] [Inhabited A]
    {k : ℕ} (g : A × B → EuclideanSpace ℝ (Fin k)) :
    IsWeaklyApproachableByPlayerOne g Set.univ := by
  rw [isWeaklyApproachableByPlayerOne_iff]
  refine ⟨isClosed_univ, fun ε hε => ⟨0, fun n _ => ⟨fun _ _ => PMF.pure default, fun τ => ?_⟩⟩⟩
  rw [expectedDistance_univ]
  exact zero_le

/-- For every vector payoff on finite action sets, with player 2 having an action, the whole space
is weakly approachable by player 2. -/
theorem univ_isWeaklyApproachableByPlayerTwo {A B : Type*} [Fintype A] [Fintype B] [Inhabited B]
    {k : ℕ} (g : A × B → EuclideanSpace ℝ (Fin k)) :
    IsWeaklyApproachableByPlayerTwo g Set.univ := by
  rw [isWeaklyApproachableByPlayerTwo_iff]
  refine ⟨isClosed_univ, fun ε hε => ⟨0, fun n _ => ⟨fun _ _ => PMF.pure default, fun σ => ?_⟩⟩⟩
  rw [expectedDistance_univ]
  exact zero_le

/-- For finite nonempty action sets and every vector payoff, the empty set is weakly approachable
by neither player. -/
theorem empty_not_isWeaklyApproachable {A B : Type*} [Fintype A] [Fintype B] [Nonempty A]
    [Nonempty B] {k : ℕ} (g : A × B → EuclideanSpace ℝ (Fin k)) :
    ¬ IsWeaklyApproachableByPlayerOne g ∅ ∧ ¬ IsWeaklyApproachableByPlayerTwo g ∅ :=
  ⟨not_isWeaklyApproachableByPlayerOne_empty g, not_isWeaklyApproachableByPlayerTwo_empty g⟩

/-- The payoff on two actions for each player that records both actions in $\mathbb{R}^2$. -/
private noncomputable def record (p : Bool × Bool) : EuclideanSpace ℝ (Fin 2) :=
  !₂[if p.1 then 1 else 0, if p.2 then 1 else 0]

/-- With two actions for each player and the payoff `record`, the empty set is weakly approachable
by neither player. -/
theorem empty_not_isWeaklyApproachable_record :
    ¬ IsWeaklyApproachableByPlayerOne record ∅ ∧ ¬ IsWeaklyApproachableByPlayerTwo record ∅ :=
  ⟨not_isWeaklyApproachableByPlayerOne_empty record,
    not_isWeaklyApproachableByPlayerTwo_empty record⟩

end CSLibExtTest.GameTheory.WeakApproachability
