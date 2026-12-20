/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ThreeDimensionalAssignmentDefs

/-! # Empty axes, malformed tables and the budget boundary -/

namespace CSLibExtTest.Complexity.NPComplete.ThreeDimensionalAssignmentDefs

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ThreeDimensionalAssignment

private def emptyTable (q k : ℕ) : ThreeDimensionalAssignmentInstance := (0, q, 0, [], k)

example : threeDimensionalAssignmentDec (bitEncode (emptyTable 0 1)) = true := by
  simp only [threeDimensionalAssignmentDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by unfold WellFormed emptyTable; decide, ∅, by decide, by decide, by decide, by simp⟩

-- Empty rows do not excuse failing to cover an element of the second axis.
example : threeDimensionalAssignmentDec (bitEncode (emptyTable 1 1)) = false := by
  simp only [threeDimensionalAssignmentDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, A, -, hy, -⟩
  obtain ⟨t, -⟩ := Finset.card_eq_one.mp (hy ⟨0, by decide⟩)
  exact Fin.elim0 t.1

example : threeDimensionalAssignmentDec (bitEncode (emptyTable 0 0)) = false := by
  simp [threeDimensionalAssignmentDec, WellFormed, emptyTable]

private def single (r : ℕ) : ThreeDimensionalAssignmentInstance := (1, 1, r, [[[3]]], 2)

example : ¬WellFormed (single 2) := by unfold WellFormed single; decide

example : threeDimensionalAssignmentDec (bitEncode (single 1)) = false := by
  simp only [threeDimensionalAssignmentDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, A, hx, -, -, hs⟩
  have h : A.filter (fun t => t.1 = ⟨0, by decide⟩) = A := by
    apply Finset.filter_true_of_mem
    exact fun t _ => (by decide : ∀ a : Fin 1, a = ⟨0, by decide⟩) t.1
  have hc := hx ⟨0, by decide⟩
  rw [h] at hc
  obtain ⟨t, rfl⟩ := Finset.card_eq_one.mp hc
  rw [Finset.sum_singleton] at hs
  exact (by decide : ∀ v : Triple (single 1), ¬cost (single 1) v ≤ 2) t hs

end CSLibExtTest.Complexity.NPComplete.ThreeDimensionalAssignmentDefs
