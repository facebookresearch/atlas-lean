/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.ProductionEconomyBounded

/-! # Tests for `ProductionEconomyBounded` -/

open WantedExt.Economics.ProductionEconomyWalrasianEquilibriumWanted
open WantedExt.Economics.ProductionEconomyBoundedWanted

example {I J K : ℕ}
    (E : ProductionEconomy I J K)
    (hX : ∀ i, (E.X i).Nonempty ∧ IsClosed (E.X i) ∧ Convex ℝ (E.X i) ∧
      E.X i ⊆ Set.Ici 0)
    (hY : ∀ j, (E.Y j).Nonempty ∧ IsClosed (E.Y j) ∧ Convex ℝ (E.Y j))
    (hPrice : ∃ p : Fin K → ℝ, (∀ k, 0 < p k) ∧ ∀ j,
      let maximizers : Set (Fin K → ℝ) :=
        {y ∈ E.Y j | IsMaxOn (fun w => p ⬝ᵥ w) (E.Y j) y}
      maximizers.Nonempty ∧ Bornology.IsBounded maximizers) :
    (walrasianEquilibriumSpecification I J K E).IsBounded :=
  isBounded_of_boundedProfitMaximizers E hX hY hPrice

example :
    let E : ProductionEconomy 1 0 1 :=
      { consumer_pos := Nat.one_pos
        X := fun _ => Set.Ici 0
        u := fun _ _ => 0
        e := fun _ _ => 1
        θ := fun _ j => j.elim0
        θ_nonneg := fun _ j => j.elim0
        θ_sum := fun j => j.elim0
        Y := fun j => j.elim0 }
    (walrasianEquilibriumSpecification 1 0 1 E).IsBounded := by
  intro E
  refine isBounded_of_boundedProfitMaximizers E ?_ ?_ ?_
  · intro _
    dsimp only [E]
    refine ⟨⟨0, fun _ => le_rfl⟩, isClosed_Ici, ?_, Set.Subset.rfl⟩
    intro x hx y hy a b ha hb _ k
    exact add_nonneg (mul_nonneg ha (hx k)) (mul_nonneg hb (hy k))
  · intro j; exact j.elim0
  · exact ⟨fun _ => 1, fun _ => zero_lt_one, fun j => j.elim0⟩
