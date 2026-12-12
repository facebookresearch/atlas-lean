/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PureNashGraphicalGamesDefs

namespace MetaMathlibExt.Complexity.NPComplete.PureNashGraphicalGames

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : PureNashGraphicalGamesInstance) :
    pureNashGraphicalGamesDec (bitEncode i) = true ↔ WellFormed i ∧ PureNashGraphicalGamesFeasible i := by
  simp [pureNashGraphicalGamesDec, bitDecode_bitEncode]

/-- Two players with two actions each, neighbours of each other; player `0` scores `1` when the
actions match and player `1` when they differ. -/
private abbrev pennies : PureNashGraphicalGamesInstance :=
  [(2, [1], [([0, 0], 1), ([0, 1], 0), ([1, 0], 0), ([1, 1], 1)]),
    (2, [0], [([0, 0], 0), ([0, 1], 1), ([1, 0], 1), ([1, 1], 0)])]

/-- `combinedStrategies` lists every pair of an action of the player and one of its
neighbour. -/
example : combinedStrategies pennies 0 = [[0, 0], [1, 0], [0, 1], [1, 1]] := by decide

/-- `utility` looks up the actions of the player and its neighbour, in that order. -/
example : utility pennies 0 (fun q => if q = 0 then 1 else 0) = 0 ∧
    utility pennies 1 (fun q => if q = 0 then 1 else 0) = 1 := by decide

/-- A key with no cell in the table has utility `0`. -/
example : utility pennies 0 (fun _ => 5) = 0 := by decide

/-- One player with one action and utility `5` is in equilibrium. -/
example :
    pureNashGraphicalGamesDec
        (bitEncode ([(1, [], [([0], 5)])] : PureNashGraphicalGamesInstance)) = true := by
  have hn : ∀ p : Fin ([(1, [], [([0], 5)])] : PureNashGraphicalGamesInstance).length,
      0 < numActions [(1, [], [([0], 5)])] p := fun ⟨p, hp⟩ => by
    obtain rfl : p = 0 := by simpa using hp
    exact Nat.one_pos
  refine (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, hn, fun p => ⟨0, hn p⟩,
    fun p t => le_of_eq ?_⟩
  obtain ⟨p, hp⟩ := p
  obtain rfl : p = 0 := by simpa using hp
  congr 2
  exact Fin.ext (by have := t.2; simp [numActions] at this; omega)

/-- Matching pennies is well formed. -/
example : WellFormed pennies := by
  unfold WellFormed; decide

/-- A table missing the cell of a combined strategy is malformed. -/
example :
    pureNashGraphicalGamesDec
        (bitEncode ([(2, [], [([0], 5)])] : PureNashGraphicalGamesInstance)) = false := by
  have hw : ¬ WellFormed ([(2, [], [([0], 5)])] : PureNashGraphicalGamesInstance) := by
    unfold WellFormed; decide
  simp [pureNashGraphicalGamesDec, bitDecode_bitEncode, hw]

/-- A player that is its own neighbour, and a player without actions, are malformed. -/
example : ¬ WellFormed ([(1, [0], [([0, 0], 5)])] : PureNashGraphicalGamesInstance) ∧
    ¬ WellFormed ([(0, [], [])] : PureNashGraphicalGamesInstance) := by
  constructor <;> (unfold WellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : pureNashGraphicalGamesDec [true] = false := by
  have h : bitDecode (α := PureNashGraphicalGamesInstance) [true] = none := rfl
  simp [pureNashGraphicalGamesDec, h]

end MetaMathlibExt.Complexity.NPComplete.PureNashGraphicalGames
