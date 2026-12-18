/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MatchingPennies

/-! # Tests for matching pennies -/

namespace MathlibExtTest.GameTheory.MatchingPennies

open Convexity (StdSimplex)
open MathlibExt.GameTheory MathlibExt.GameTheory.MixedNashExistence

-- The payoff table: player `0` wins on a match and player `1` on a mismatch.
example : matchingPennies.payoff 0 ![true, true] = 1 ∧
    matchingPennies.payoff 1 ![true, true] = -1 := by
  simp [matchingPennies]

example : matchingPennies.payoff 0 ![false, true] = -1 ∧
    matchingPennies.payoff 1 ![false, true] = 1 := by
  simp [matchingPennies]

-- The game is zero-sum at every pure profile.
example (σ : Fin 2 → Bool) : matchingPennies.payoff 0 σ + matchingPennies.payoff 1 σ = 0 := by
  by_cases h : σ 0 = σ 1 <;> simp [matchingPennies, h]

-- The pure clause is about the root `IsPureNash`, the condition of a pure Nash equilibrium of a
-- finite game in cost form.
example : ∀ σ : Fin 2 → Bool, ¬ _root_.IsPureNash matchingPennies.cost σ :=
  matchingPennies_no_pure_nash_unique_mixed_nash.2.1

-- Through the cost adapter, no pure profile is a Nash equilibrium of the payoff form either.
example (σ : Fin 2 → Bool) : ¬ matchingPennies.IsNash σ := by
  rw [StrategicGame.isNash_iff_isPureNash_cost]
  exact matchingPennies_no_pure_nash_unique_mixed_nash.2.1 σ

-- Pure profiles, as point masses, are not mixed Nash equilibria.
example (s : Fin 2 → Bool) :
    ¬ IsMixedNash matchingPennies.payoff (fun i => StdSimplex.single (s i)) := by
  rw [matchingPennies_no_pure_nash_unique_mixed_nash.2.2.2]
  intro h
  have h0 := h 0 (s 0)
  norm_num [StdSimplex.weights_single] at h0

-- A profile in which both players play `true` with probability `1 / 3` is not an equilibrium.
example (τ : StdSimplex ℝ Bool) (hτ : τ.weights true = 1 / 3) :
    ¬ IsMixedNash matchingPennies.payoff ![τ, τ] := by
  rw [matchingPennies_no_pure_nash_unique_mixed_nash.2.2.2]
  intro h
  have h0 := h 0 true
  simp only [Matrix.cons_val_zero, hτ] at h0
  norm_num at h0

-- The equilibrium that Nash's theorem provides is the uniform profile.
example : ∃ σ : Fin 2 → StdSimplex ℝ Bool, ∀ i b, (σ i).weights b = 1 / 2 := by
  obtain ⟨σ, hσ⟩ := exists_isMixedNash matchingPennies.payoff
  exact ⟨σ, (matchingPennies_no_pure_nash_unique_mixed_nash.2.2.2 σ).1 hσ⟩

-- Any two mixed Nash equilibria coincide.
example (σ σ' : Fin 2 → StdSimplex ℝ Bool) (h : IsMixedNash matchingPennies.payoff σ)
    (h' : IsMixedNash matchingPennies.payoff σ') : σ = σ' :=
  matchingPennies_no_pure_nash_unique_mixed_nash.2.2.1.unique h h'

end MathlibExtTest.GameTheory.MatchingPennies
