/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PlayerSpecificCongestion
import Mathlib.Tactic

/-! # Tests for congestion games with player-specific costs

* With favorite resources, the profile $(0, 1, 2)$, each player alone on its favorite, is a pure
  Nash equilibrium, as the existence theorem promises, while not every sequence of improving moves
  is finite.
* Two players with two resources and different costs: every sequence of improving moves is finite.

Every hypothesis of the theorems is proved for these examples. -/

namespace MathlibExtTest.GameTheory.PlayerSpecificCongestion

open MathlibExt.GameTheory.PotentialGame MathlibExt.GameTheory.PlayerSpecificCongestion

/-- With favorite resources a pure Nash equilibrium exists. -/
example : ∃ s, IsPureNash (cost favorite) s :=
  exists_isPureNash favorite favorite_monotone

/-- Each player alone on its favorite resource is a pure Nash equilibrium. -/
example : IsPureNash (cost favorite) ![0, 1, 2] := by
  intro i a
  simp only [cost, favorite, Nat.cast_le]
  revert i a
  decide

/-- With favorite resources not every sequence of improving moves is finite. -/
example : ¬ HasFIP (cost favorite) := not_hasFIP_favorite.1

/-- Two players, two resources: player `0` pays the load on `true` and twice the load on `false`,
player `1` the reverse; every sequence of improving moves is finite. -/
example : HasFIP (cost fun (i : Fin 2) (r : Bool) (k : ℕ) =>
    if (i = 0) = r then (k : ℝ) else 2 * k) := by
  refine hasFIP_of_bool _ fun i r k l hkl => ?_
  have : (k : ℝ) ≤ l := by exact_mod_cast hkl
  split_ifs <;> linarith

end MathlibExtTest.GameTheory.PlayerSpecificCongestion
