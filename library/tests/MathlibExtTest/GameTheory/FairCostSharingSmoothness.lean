/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.FairCostSharingSmoothness
import Mathlib.Tactic.FinCases

open Finset MathlibExt.GameTheory.PotentialGame MathlibExt.GameTheory.NoRegretDynamics
open MathlibExt.GameTheory.PotentialGame.FairCostSharing

private noncomputable def game : FairCostSharing (Fin 3) Bool (fun _ => Bool) :=
  parallelLinks (Fin 3) (3 / 2) 3 (by norm_num) (by norm_num)

private abbrev high : Fin 3 → Bool := fun _ => true
private abbrev low : Fin 3 → Bool := fun _ => false

private theorem cost_high (i : Fin 3) : game.toCongestionGame.cost i high = 1 := by
  dsimp only [game]
  rw [parallelLinks_cost]
  norm_num [high]

private theorem cost_switch (i : Fin 3) :
    game.toCongestionGame.cost i (Function.update high i false) = 3 / 2 := by
  dsimp only [game]
  rw [parallelLinks_cost, Function.update_self]
  have h : (#{j | Function.update high i false j = false} : ℕ) = 1 := by
    fin_cases i <;> decide
  norm_num [h]

private theorem socialCost_high : socialCost game.toCongestionGame.cost high = 3 := by
  dsimp only [game]
  rw [parallelLinks_socialCost]
  simp [high]

private theorem socialCost_low : socialCost game.toCongestionGame.cost low = 3 / 2 := by
  dsimp only [game]
  rw [parallelLinks_socialCost]
  simp [low]

-- A split profile uses both links and pays for both.
example : socialCost game.toCongestionGame.cost (Function.update high 0 false) = 9 / 2 := by
  dsimp only [game]
  rw [parallelLinks_socialCost]
  have h₀ : ∃ i, Function.update high 0 false i = false := ⟨0, rfl⟩
  have h₁ : ∃ i, Function.update high 0 false i = true := ⟨1, rfl⟩
  norm_num [h₀, h₁]

-- This pair saturates the smoothness bound: each deviator pays for the cheaper link alone.
example : (∑ i, game.toCongestionGame.cost i (Function.update high i (low i))) =
    3 * socialCost game.toCongestionGame.cost low := by
  simp [low, cost_switch, socialCost_low]

-- Every actual switch from the high-cost profile is strictly worse for the deviator.
example (i : Fin 3) : game.toCongestionGame.cost i high <
    game.toCongestionGame.cost i (Function.update high i false) := by
  rw [cost_high, cost_switch]
  norm_num

private theorem cost_le_update (i : Fin 3) (a : Bool) : game.toCongestionGame.cost i high ≤
    game.toCongestionGame.cost i (Function.update high i a) := by
  cases a
  · rw [cost_high, cost_switch]
    norm_num
  · have h : Function.update high i true = high := Function.update_eq_self i high
    rw [h]

-- The cheap consensus is optimal, and the bad equilibrium costs twice as much.
example :
    (∀ t, socialCost game.toCongestionGame.cost low ≤ socialCost game.toCongestionGame.cost t) ∧
    socialCost game.toCongestionGame.cost high / socialCost game.toCongestionGame.cost low = 2 := by
  rw [socialCost_high, socialCost_low]
  refine ⟨fun t => ?_, by norm_num⟩
  dsimp only [game]
  rw [parallelLinks_socialCost]
  cases h : t 0
  · have h₀ : ∃ i, t i = false := ⟨0, h⟩
    simp only [h₀, ite_true]
    split_ifs <;> norm_num
  · have h₁ : ∃ i, t i = true := ⟨0, h⟩
    simp only [h₁, ite_true]
    split_ifs <;> norm_num

-- With no players, neither link contributes, even though both links cost something.
example : socialCost (parallelLinks (Fin 0) 1 3 (by norm_num) (by norm_num)).toCongestionGame.cost
    (fun _ => true) = 0 := by
  rw [parallelLinks_socialCost]
  simp

-- At the boundary ε = 0, a switch ties and the bad-to-optimal ratio reaches the factor 3.
example :
    let boundary := parallelLinks (Fin 3) 1 3 (by norm_num) (by norm_num)
    boundary.toCongestionGame.cost 0 high =
      boundary.toCongestionGame.cost 0 (Function.update high 0 false) ∧
    socialCost boundary.toCongestionGame.cost high / socialCost boundary.toCongestionGame.cost low =
      3 := by
  dsimp only
  rw [parallelLinks_cost, parallelLinks_cost, Function.update_self,
    parallelLinks_socialCost, parallelLinks_socialCost]
  have h : (#{j | Function.update high (0 : Fin 3) false j = false} : ℕ) = 1 := by decide
  norm_num [h, high, low]

private noncomputable def dirac (s : Fin 3 → Bool) : ℝ :=
  if s = high then 1 else 0

private theorem sum_dirac_mul (f : (Fin 3 → Bool) → ℝ) : ∑ s, dirac s * f s = f high := by
  simp [dirac, ite_mul]

-- The point mass at the high profile is normalized and no fixed strategy lowers a player's
-- expected cost. Its expected social cost is 3, which is at most 3 times the optimum 3/2.
example : (∀ s, 0 ≤ dirac s) ∧ ∑ s, dirac s = 1 ∧
    (∀ i a, ∑ s, dirac s * game.toCongestionGame.cost i s ≤
      ∑ s, dirac s * game.toCongestionGame.cost i (Function.update s i a)) ∧
    (∑ s, dirac s * socialCost game.toCongestionGame.cost s) = 3 ∧
    (∑ s, dirac s * socialCost game.toCongestionGame.cost s) ≤
      3 * socialCost game.toCongestionGame.cost low := by
  refine ⟨fun s => ?_, ?_, ?_, ?_, ?_⟩
  · unfold dirac
    split_ifs <;> norm_num
  · simpa using sum_dirac_mul (fun _ => 1)
  · intro i a
    rw [sum_dirac_mul, sum_dirac_mul]
    exact cost_le_update i a
  · rw [sum_dirac_mul, socialCost_high]
  · rw [sum_dirac_mul, socialCost_high, socialCost_low]
    norm_num

-- API clients use the new bounds on the same game without opening the equilibrium predicates.
example {s : Fin 3 → Bool} (hs : IsPureNash game.toCongestionGame.cost s) :
    socialCost game.toCongestionGame.cost s ≤ 3 * socialCost game.toCongestionGame.cost low := by
  simpa using (smoothness_and_price_of_anarchy game).1.2.1 s hs low

example {σ : (Fin 3 → Bool) → ℝ} (hσ : IsCoarseCorrelatedEq game.toCongestionGame.cost σ 0) :
    (∑ s, σ s * socialCost game.toCongestionGame.cost s) ≤
      3 * socialCost game.toCongestionGame.cost low := by
  simpa using (smoothness_and_price_of_anarchy game).1.2.2 σ hσ low

#print axioms smoothness_and_price_of_anarchy
