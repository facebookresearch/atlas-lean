/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.HarmonicStabilityNetwork
import Mathlib.Tactic.NormNum

/-! # Tests for the `H_k` price of stability network

* Three players: `H_3 = 11/6`, and for `r = 9/5 < 11/6` some `ε > 0` makes all bypasses the unique
  pure Nash equilibrium, costing more than `9/5` times the optimum, so all trunks is not one.
* Two players at `ε = 0`: all bypasses costs `3/2` and all trunks `1`, and both are equilibria.
* The undirected network with four players has six vertices and price of stability `1`.
* One player: `H_1 = 1`, and the theorem still applies.
-/

namespace MathlibExtTest.GameTheory.HarmonicStabilityNetwork

open MathlibExt.GameTheory.FairConnection.HarmonicNetwork
open MathlibExt.GameTheory.PotentialGame MathlibExt.GameTheory.NoRegretDynamics
open MathlibExt.GameTheory.PriceOfAnarchy
open scoped NNReal

theorem harmonic_three : (harmonic 3 : ℝ) = 11 / 6 := by
  norm_num [harmonic, Finset.sum_range_succ]

-- With three players and `r = 9/5`, all bypasses is the unique equilibrium for some `ε > 0`, so
-- all trunks is not an equilibrium.
example : ∃ ε : ℝ≥0, 0 < ε ∧ IsPureNash (cost 3 ε false) (allBypass 3 ε false) ∧
    ¬ IsPureNash (cost 3 ε false) (allTrunk 3 ε false) ∧
    9 / 5 * optCost (cost 3 ε false) < socialCost (cost 3 ε false) (allBypass 3 ε false) := by
  obtain ⟨-, h, -⟩ := harmonic_priceOfStability_tight 3 (by norm_num)
  obtain ⟨ε, hε, huniq, hcost⟩ := h (9 / 5) (by rw [harmonic_three]; norm_num)
  refine ⟨ε, hε, (huniq _).mpr rfl, fun hT => ?_, hcost⟩
  have h1 := (huniq _).mp hT
  have h2 := congrFun h1 0
  have := congrArg Subtype.val h2
  simp [allTrunk, allBypass, trunkRoute, bypassRoute] at this

-- With two players at `ε = 0`, all bypasses costs `3/2` and all trunks `1`.
example : IsPureNash (cost 2 0 false) (allBypass 2 0 false) ∧
    socialCost (cost 2 0 false) (allBypass 2 0 false) = 3 / 2 ∧
    IsPureNash (cost 2 0 false) (allTrunk 2 0 false) ∧
    socialCost (cost 2 0 false) (allTrunk 2 0 false) = 1 := by
  obtain ⟨-, -, ⟨h1, h2, h3, h4⟩, -⟩ := harmonic_priceOfStability_tight 2 (by norm_num)
  refine ⟨h1, ?_, h3, h4⟩
  rw [h2]
  norm_num [harmonic, Finset.sum_range_succ]

-- The undirected network with four players has six vertices and price of stability `1`.
example : Fintype.card (Vertex 4) = 6 ∧
    IsPriceOfStability (cost 4 (1 / 2) true) (pureNashEquilibria (cost 4 (1 / 2) true)) 1 := by
  obtain ⟨h1, -, -, h4⟩ := harmonic_priceOfStability_tight 4 (by norm_num)
  exact ⟨h1, (h4 _).2.2⟩

-- With one player, `H_1 = 1`: for `r = 1/2` all bypasses is the unique equilibrium.
example : ∃ ε : ℝ≥0, 0 < ε ∧ ∀ s, IsPureNash (cost 1 ε false) s ↔ s = allBypass 1 ε false := by
  obtain ⟨-, h, -⟩ := harmonic_priceOfStability_tight 1 le_rfl
  obtain ⟨ε, hε, huniq, -⟩ := h (1 / 2) (by norm_num [harmonic])
  exact ⟨ε, hε, huniq⟩

end MathlibExtTest.GameTheory.HarmonicStabilityNetwork
