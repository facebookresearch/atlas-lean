/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.BattleshipsMemNP

/-! # Battleships membership and boundary cases -/

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.Battleships

example : battleshipsDec ∈ Cslib.Complexity.NP := battleships_mem_NP

-- An empty string is not an encoded instance, but an empty board with no fleet is solvable.
example : battleshipsDec [] = false := by
  have hx : bitDecode (α := BattleshipsInstance) [] = none := rfl
  simp [battleshipsDec, hx]

example : battleshipsDec (bitEncode (([], [], [], []) : BattleshipsInstance)) = true := by
  simp only [battleshipsDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [WellFormed], [], ?_⟩
  simp [List.getD]

-- Repeating a given is malformed even if the two entries agree.
example : battleshipsDec (bitEncode
    (([0], [0], [], [((0, 0), false), ((0, 0), false)]) : BattleshipsInstance)) = false := by
  simp [battleshipsDec, WellFormed]

-- A horizontal ship includes its last segment but not the following cell.
example : (2, 5) ∈ shipCells ((2, 3), false, 3) := ⟨2, by decide, rfl⟩

example : (2, 6) ∉ shipCells ((2, 3), false, 3) := by
  rintro ⟨t, ht, he⟩
  change t < 3 at ht
  have h : 6 = 3 + t := congrArg Prod.snd he
  omega

-- Even diagonal contact violates the separation condition.
example : Near (0, 0) (1, 1) := by simp [Near]

#print axioms battleships_mem_NP
