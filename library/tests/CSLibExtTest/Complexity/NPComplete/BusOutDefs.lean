/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.BusOutDefs

/-! # Tests for BUS OUT moves and instance validation -/

namespace CSLibExtTest.Complexity.NPComplete.BusOutDefs

open MetaMathlibExt.Complexity.NPComplete.BusOut
open MetaMathlibExt.BitstringEncoding

-- Dispatch, fill one seat and then release the spot on the final boarding.
private def twoSeats : BusOutInstance := ([(4, 2)], [], [4, 4], 1)

example : busOutDec (bitEncode twoSeats) = true := by
  simp only [busOutDec, bitDecode_bitEncode, decide_eq_true_eq]
  constructor
  · refine ⟨by simp [twoSeats], ?_, by simp [twoSeats], by decide, ?_⟩
    · intro a h
      cases h with
      | single h | tail _ h => simp [Blocks, twoSeats] at h
    · intro x
      by_cases h : 4 = x <;> simp [twoSeats, h]
  · let bus : Fin twoSeats.1.length := ⟨0, by decide⟩
    have empty : Finset.univ.erase bus = ∅ := by decide +revert
    apply Relation.ReflTransGen.head (b := (∅, [4, 4], [some (4, 2)]))
    · refine Or.inr ⟨?_, bus, Finset.mem_univ _, ?_, 0, rfl, ?_⟩
      · simp [CanBoard, twoSeats, List.getElem?_singleton]
      · simp [Blocks, twoSeats]
      · simp only [empty]; rfl
    · apply Relation.ReflTransGen.head (b := (∅, [4], [some (4, 1)]))
      · exact Or.inl ⟨4, [4], 0, 1, rfl, rfl, rfl⟩
      · exact .single (.inl ⟨4, [], 0, 0, rfl, rfl, rfl⟩)

-- A self-blocking bus violates acyclicity even if seat and passenger counts agree.
example : busOutDec (bitEncode (([(0, 1)], [(0, 0)], [0], 1) : BusOutInstance)) = false := by
  simp only [busOutDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  exact fun h => h.1.2.1 0 (.single (by simp [Blocks]))

example : busOutDec [] = false := rfl

end CSLibExtTest.Complexity.NPComplete.BusOutDefs
