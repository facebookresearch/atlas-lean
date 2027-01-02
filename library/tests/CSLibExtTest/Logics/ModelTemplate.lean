/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Logics.ModelTemplate

namespace Cslib.Logic.ComputationalStrategies.Tests

-- Binary numerals start at `0` and have no leading zeros.
example : binary 0 = [.zero] := by
  simp [binary_def, Nat.toDigits_zero]

example : binary 1 = [.one] := by
  simp [binary_def, Nat.toDigits_of_lt_base (show 1 < 2 by decide)]

example : binary 6 = [.one, .one, .zero] := by
  simp [binary_def, Nat.toDigits_eq_ite (show 1 < 2 by decide)]

-- The delimiters `#00#` and `#01#` open and close a list, and `#` separates its entries.
example : encodeList [] = [.sep, .zero, .zero, .sep, .sep, .zero, .one, .sep] := by decide +kernel
example : encodeList [[.one], [.zero]] =
    [.sep, .zero, .zero, .sep, .one, .sep, .zero, .sep, .zero, .one, .sep] := by decide +kernel

-- One player, who cannot tell any two of the `n + 1` states apart and has the single action `0`,
-- which moves every state to its successor modulo `n + 1`. The proposition `0` holds at state `0`.
private def ring (n : ℕ) : Game Unit ℕ ℕ where
  finitePlayers := inferInstance
  nonemptyPlayers := inferInstance
  numStates := n + 1
  numStates_pos := Nat.succ_pos n
  initial := 0
  props := {0}
  val p := if p = 0 then {0} else ∅
  val_eq_empty p hp := by simp_all
  actions := {0}
  actions_nonempty := Finset.singleton_nonempty 0
  indist _ := ⟨fun _ _ => True, ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩⟩
  decIndist _ _ _ := instDecidableTrue
  rep _ _ := {0}
  rep_subset _ _ := subset_rfl
  rep_nonempty _ _ := Finset.singleton_nonempty 0
  rep_eq_of_indist _ _ _ _ := rfl
  trans q _ _ := q + 1

-- A model template may consist of a single game.
private def single : ModelTemplate Unit ℕ ℕ :=
  ⟨Unit, inferInstance, inferInstance, fun _ => ring 0⟩

-- A model template may be infinite.
private def rings : ModelTemplate Unit ℕ ℕ :=
  ⟨ℕ, inferInstance, inferInstance, ring⟩

example : (single.game ()).numStates = 1 := rfl
example (n : ℕ) : (rings.game n).numStates = n + 1 := rfl

-- Every state of `ring n` is observed as the class of state `0`, represented by the numeral `0`.
private theorem ring_observationRep (n : ℕ) (q : Fin (ring n).numStates) :
    (ring n).observationRep () q = ⟨0, (ring n).numStates_pos⟩ :=
  le_antisymm
    (Finset.min'_le _ _ (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; trivial))
    (Fin.le_def.mpr (Nat.zero_le _))

example (n : ℕ) (q : Fin (ring n).numStates) : (ring n).encodeObservation () q = [.zero] := by
  simp [Game.encodeObservation_def, ring_observationRep, binary_def, Nat.toDigits_zero]

-- Two players, `0` and `1`, each with the actions `0` and `1` at the single state.
private def pair : Game (Fin 2) ℕ ℕ where
  finitePlayers := inferInstance
  nonemptyPlayers := inferInstance
  numStates := 1
  numStates_pos := Nat.one_pos
  initial := 0
  props := ∅
  val _ := ∅
  val_eq_empty _ _ := rfl
  actions := Finset.range 2
  actions_nonempty := ⟨0, Finset.mem_range.mpr (by decide)⟩
  indist _ := ⟨fun _ _ => True, ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩⟩
  decIndist _ _ _ := instDecidableTrue
  rep _ _ := Finset.range 2
  rep_subset _ _ := subset_rfl
  rep_nonempty _ _ := ⟨0, Finset.mem_range.mpr (by decide)⟩
  rep_eq_of_indist _ _ _ _ := rfl
  trans _ _ _ := 0

-- The profiles at a state are in lexicographic order: the first player's action varies slowest.
example : pair.profiles ⟨0, Nat.one_pos⟩ = [[0, 0], [0, 1], [1, 0], [1, 1]] := by
  simp only [Game.profiles_def, playerList_def, Fin.sort_univ, pair, Finset.sort_range]
  decide +kernel

-- The representation of a game is a list: it opens with `#00#` and closes with `#01#`.
example (n : ℕ) : ((ring n).encode).take 4 = [.sep, .zero, .zero, .sep] := by
  simp [Game.encode, encodeList]

example (n : ℕ) : ((ring n).encode).reverse.take 4 = [.sep, .one, .zero, .sep] := by
  simp [Game.encode, encodeList]

end Cslib.Logic.ComputationalStrategies.Tests
