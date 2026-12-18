/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.TrunkBypassConnectionGame
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the trunk-and-bypass fair connection game

* Each player has exactly the two routes, and they differ.
* The all-trunk profile costs less than the all-bypass profile, while its potential is larger.
* With only player `0` on the trunk, player `0` pays `2` and would pay `6/5` on its bypass, so the
  profile is not a pure Nash equilibrium.
* With players `0` and `1` on the trunk, player `2` pays `6/5` and would pay `2/3` on the trunk,
  so that profile is not a pure Nash equilibrium either.
-/

open Finset MathlibExt.GameTheory.PotentialGame
open MathlibExt.GameTheory.FairConnection.TrunkBypass

namespace MathlibExtTest.GameTheory.TrunkBypassConnectionGame

example (p : game.Strategy 0) : p = trunkRoute 0 ∨ p = bypassRoute 0 :=
  eq_trunkRoute_or_eq_bypassRoute p

example : trunkRoute 2 ≠ bypassRoute 2 := trunkRoute_ne_bypassRoute 2

example : game.toFairCostSharing.networkCost allTrunk <
    game.toFairCostSharing.networkCost allBypass := by
  obtain ⟨-, -, -, h1, -, -, h2, -, -⟩ := bestNash_not_potentialMinimizer
  rw [h1, h2]
  norm_num

example : congestion.potential allBypass < congestion.potential allTrunk := by
  obtain ⟨-, -, -, -, h1, -, -, -, -⟩ := bestNash_not_potentialMinimizer
  have h2 := (bestNash_not_potentialMinimizer).2.2.2.2.2.2.2.1 allTrunk
  rcases h2.lt_or_eq with h | h
  · exact h
  · have := (bestNash_not_potentialMinimizer).2.2.2.2.2.2.2.2 allTrunk h.ge
    exact absurd (congrFun this 0) (trunkRoute_ne_bypassRoute 0)

-- Only player `0` on the trunk.
private def oneOnTrunk : game.Profile := Function.update allBypass 0 (trunkRoute 0)

private theorem trunkUsers_oneOnTrunk : trunkUsers oneOnTrunk = {0} := by
  ext j
  simp only [trunkUsers, mem_filter, mem_univ, true_and, mem_singleton]
  by_cases hj : j = 0
  · subst hj
    simp [oneOnTrunk]
  · simp only [oneOnTrunk, Function.update_of_ne hj, allBypass, hj, iff_false]
    exact (trunkRoute_ne_bypassRoute j).symm

example : ¬IsPureNash congestion.cost oneOnTrunk := by
  intro h
  have h0 := h 0 (bypassRoute 0)
  have hdev : Function.update oneOnTrunk 0 (bypassRoute 0) = allBypass := by
    funext j
    fin_cases j <;> simp [oneOnTrunk, allBypass, Function.update]
  rw [hdev, cost_eq, cost_eq, trunkUsers_oneOnTrunk] at h0
  simp [oneOnTrunk, allBypass, (trunkRoute_ne_bypassRoute _).symm] at h0
  norm_num at h0

-- Players `0` and `1` on the trunk.
example : ¬IsPureNash congestion.cost (Function.update allTrunk 2 (bypassRoute 2)) := by
  intro h
  have h2 := h 2 (trunkRoute 2)
  have hdev : Function.update (Function.update allTrunk 2 (bypassRoute 2)) 2 (trunkRoute 2) =
      allTrunk := by
    funext j
    fin_cases j <;> simp [allTrunk, Function.update]
  have hT : trunkUsers allTrunk = univ := by simp [trunkUsers, allTrunk]
  rw [hdev, cost_eq, cost_eq, hT] at h2
  simp [allTrunk, (trunkRoute_ne_bypassRoute _).symm] at h2
  norm_num at h2

end MathlibExtTest.GameTheory.TrunkBypassConnectionGame
