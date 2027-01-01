/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.StochasticGameDeviation
import Mathlib.Tactic

/-! # Tests for stochastic games and the decision problem of one player

A game with two players, two actions each and one state, in which every joint action pays `1` to
both players: every value is `1 / (1 - γ)`, so every stationary profile is a stationary Nash
equilibrium, and each value is the optimal value of the decision problem of its player.

The examples assume a discount $0 \le \gamma < 1$; every other hypothesis of the theorems is proved
for this example. -/

namespace CSLibExtTest.Algorithms.Lean.MDP.StochasticGameDeviation

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.Simplex
  Cslib.Algorithms.Lean.MarkovDecision.Simplex.StochasticPolicy
  Cslib.Algorithms.Lean.MarkovDecision.StochasticGames StochasticGame

/-- Two players, two actions each, one state, and the reward `1` for both players. -/
def unitGame : StochasticGame (Fin 2) (Fin 1) (fun _ => Bool) where
  reward _ _ _ := 1
  prob _ _ _ := 1

theorem unitGame_stochastic : unitGame.Stochastic :=
  ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [unitGame]⟩

/-- Every value is `1 / (1 - γ)`. -/
theorem value_unitGame {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (x : Profile (Fin 1) fun _ : Fin 2 => Bool) (i : Fin 2) :
    unitGame.value unitGame_stochastic hγ0 hγ1 x i = fun _ => 1 / (1 - γ) := by
  have h1 : (1 - γ) ≠ 0 := by linarith
  refine (eq_stochValue _ _ _ _ fun s => ?_).symm
  simp only [qValue, toMDP, unitGame, Fintype.sum_unique, one_mul]
  rw [← Finset.sum_mul, sum_prob, one_mul]
  field_simp
  ring

/-- Every stationary profile is a stationary Nash equilibrium. -/
example {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (x : Profile (Fin 1) fun _ : Fin 2 => Bool) :
    unitGame.IsStationaryNash unitGame_stochastic hγ0 hγ1 x := fun i y s => by
  rw [value_unitGame, value_unitGame]

/-- Each value is the optimal value of the decision problem of its player. -/
example {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (x : Profile (Fin 1) fun _ : Fin 2 => Bool)
    (i : Fin 2) :
    unitGame.value unitGame_stochastic hγ0 hγ1 x i =
      optimalValue (unitGame.deviationMDP x i) γ (deviationMDP_stochastic unitGame_stochastic x i)
        hγ0 hγ1 :=
  (isStationaryNash_iff unitGame unitGame_stochastic hγ0 hγ1 x).1
    (fun j y s => by rw [value_unitGame, value_unitGame]) i

end CSLibExtTest.Algorithms.Lean.MDP.StochasticGameDeviation
