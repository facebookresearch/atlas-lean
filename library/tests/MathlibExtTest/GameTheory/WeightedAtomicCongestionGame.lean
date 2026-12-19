/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.WeightedAtomicCongestionGame
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

open MathlibExt.GameTheory.PotentialGame MathlibExt.GameTheory.NoRegretDynamics
open scoped NNReal

private noncomputable def weights : Fin 3 → ℝ≥0 := ![1 / 2, 2, 0]

private def route (i : Fin 3) (skip : Bool) : Finset (Fin 4) :=
  if skip then ∅ else ![{0, 1}, {0}, {0, 2}] i

private noncomputable def delay (e : Fin 4) (x : ℝ≥0) : ℝ :=
  if e = 1 then -(x : ℝ) - 2 else (x : ℝ) ^ 2 + 1

private noncomputable def game : CongestionGame (Fin 3) (Fin 4) (fun _ => Bool) where
  uses := route
  delay e n := delay e n

private def play : Fin 3 → Bool := fun _ => false

private theorem route_values :
    game.uses 0 (play 0) = {0, 1} ∧ game.uses 1 (play 1) = {0} ∧
      game.uses 2 (play 2) = {0, 2} :=
  ⟨rfl, rfl, rfl⟩

-- Resource 0 is shared, resource 1 is used by the half-weight player alone, resource 2 is
-- used only by the zero-weight player, and resource 3 is unused.
private theorem load_values :
    game.weightedLoad weights play 0 = 5 / 2 ∧ game.weightedLoad weights play 1 = 1 / 2 ∧
      game.weightedLoad weights play 2 = 0 ∧ game.weightedLoad weights play 3 = 0 := by
  simp only [CongestionGame.weightedLoad_eq_sum_ite, Fin.sum_univ_three]
  norm_num [game, route, play, weights]

-- Player 0 pays (1/2) × (29/4 - 5/2), player 1 pays 2 × (29/4), and player 2 pays zero.
private theorem cost_values :
    game.weightedCost weights delay 0 play = 19 / 8 ∧
      game.weightedCost weights delay 1 play = 29 / 2 ∧
      game.weightedCost weights delay 2 play = 0 := by
  obtain ⟨hu0, hu1, hu2⟩ := route_values
  obtain ⟨h0, h1, h2, _⟩ := load_values
  simp only [CongestionGame.weightedCost_eq_sum, hu0, hu1, hu2]
  simp [Finset.sum_insert, h0, h1, h2]
  norm_num [weights, delay]

-- Compute the resource sum directly: (5/2) × (29/4) - (1/2) × (5/2) = 135/8.
private theorem social_value : game.weightedSocialCost weights delay play = 135 / 8 := by
  obtain ⟨h0, h1, h2, h3⟩ := load_values
  rw [CongestionGame.weightedSocialCost_eq_sum_resources]
  simp only [Fin.sum_univ_four, h0, h1, h2, h3]
  norm_num [delay]

-- The player total independently gives 19/8 + 29/2 + 0 = 135/8.
example : game.weightedSocialCost weights delay play = ∑ i, game.weightedCost weights delay i play := by
  obtain ⟨h0, h1, h2⟩ := cost_values
  rw [social_value]
  norm_num [Fin.sum_univ_three, h0, h1, h2]

-- With no selected resources the social cost is zero, even though latency at zero is
-- nonzero on each resource.
example : game.weightedSocialCost weights delay (fun _ => true) = 0 := by
  simp [CongestionGame.weightedSocialCost_eq_sum_resources,
    CongestionGame.weightedLoad_eq_sum_ite, game, route]

-- At unit weights the shared load is 3 and the other selected resources have load 1.
-- Compute these values and the resulting charges without applying the recovery theorems.
private theorem unit_load_values :
    game.weightedLoad (fun _ => 1) play 0 = 3 ∧ game.weightedLoad (fun _ => 1) play 1 = 1 ∧
      game.weightedLoad (fun _ => 1) play 2 = 1 ∧ game.weightedLoad (fun _ => 1) play 3 = 0 := by
  simp only [CongestionGame.weightedLoad_eq_sum_ite, Fin.sum_univ_three]
  norm_num [game, route, play]

example : game.weightedCost (fun _ => 1) delay 0 play = 7 := by
  obtain ⟨hu0, _, _⟩ := route_values
  obtain ⟨h0, h1, _, _⟩ := unit_load_values
  rw [CongestionGame.weightedCost_eq_sum, hu0]
  simp [Finset.sum_insert, h0, h1]
  norm_num [delay]

example : game.weightedSocialCost (fun _ => 1) delay play = 29 := by
  obtain ⟨h0, h1, h2, h3⟩ := unit_load_values
  rw [CongestionGame.weightedSocialCost_eq_sum_resources]
  simp only [Fin.sum_univ_four, h0, h1, h2, h3]
  norm_num [delay]

-- Client: the public bridges translate any profile of the fixture to the existing
-- unweighted API when all weights are one.
example (s : Fin 3 → Bool) :
    game.weightedLoad (fun _ => 1) s 0 = (game.load s 0 : ℝ≥0) ∧
      game.weightedCost (fun _ => 1) delay 0 s = game.cost 0 s ∧
      game.weightedSocialCost (fun _ => 1) delay s = socialCost game.cost s :=
  ⟨game.weightedLoad_one s 0, game.weightedCost_one delay (fun _ _ => rfl) 0 s,
    game.weightedSocialCost_one delay (fun _ _ => rfl) s⟩
