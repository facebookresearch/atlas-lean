/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ArrayPartitionDefs

namespace MetaMathlibExt.Complexity.NPComplete.ArrayPartition

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The `2 × 2` array of ones with `p` parts per side and bound `B`. -/
private abbrev ones (p B : ℕ) : ArrayPartitionInstance := ([[1, 1], [1, 1]], p, B)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : ArrayPartitionInstance) :
    arrayPartitionDec (bitEncode i) = true ↔ WellFormed i ∧ ArrayPartitionFeasible i := by
  simp [arrayPartitionDec, bitDecode_bitEncode]

/-- `entry` reads a missing row or column as `0`. -/
example : entry [[1, 2], [3]] 1 1 = 0 ∧ entry [[1, 2], [3]] 5 0 = 0 ∧
    entry [[1, 2], [3]] 0 1 = 2 := by
  decide

/-- Cutting both sides at `1` makes four blocks of sum `1`. -/
private theorem ones_feasible : ArrayPartitionFeasible (ones 2 1) :=
  ⟨[0, 1, 2], [0, 1, 2], by unfold IsDividers; decide, by unfold IsDividers; decide, by decide⟩

/-- The decision problem accepts the array of ones split into four blocks with bound `1`. -/
example : arrayPartitionDec (bitEncode (ones 2 1)) = true := by
  have hw : WellFormed (ones 2 1) := by unfold WellFormed; decide
  simp [arrayPartitionDec, bitDecode_bitEncode, hw, ones_feasible]

/-- With one part per side the single block holds the whole sum `4`, above the bound `3`. -/
private theorem ones_whole_infeasible : ¬ ArrayPartitionFeasible (ones 1 3) := by
  rintro ⟨h, v, hh, hv, hb⟩
  obtain ⟨hhl, hh0, hh1, -⟩ := hh
  obtain ⟨hvl, hv0, hv1, -⟩ := hv
  match h, v, hhl, hvl, hh0, hh1, hv0, hv1 with
  | [a, b], [c, d], _, _, hh0, hh1, hv0, hv1 =>
    simp at hh0 hh1 hv0 hv1
    subst hh0 hh1 hv0 hv1
    exact absurd (hb 0 (by decide) 0 (by decide)) (by decide)

/-- The decision problem rejects the well-formed array with one part and bound `3`. -/
example : WellFormed (ones 1 3) ∧ arrayPartitionDec (bitEncode (ones 1 3)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [arrayPartitionDec, bitDecode_bitEncode, ones_whole_infeasible]

/-- Dividers increase strictly, so a `1 × 1` array has no split into two parts. -/
private theorem too_many_parts_infeasible :
    ¬ ArrayPartitionFeasible (([[1]], 2, 5) : ArrayPartitionInstance) := by
  rintro ⟨h, -, ⟨-, h0, h2, hinc⟩, -⟩
  have a := hinc 0 (by decide)
  have b := hinc 1 (by decide)
  change h.getD 0 0 = 0 at h0
  change h.getD 2 0 = 1 at h2
  simp only [Nat.reduceAdd, zero_add] at a b
  omega

/-- The decision problem rejects the well-formed `1 × 1` array with two parts. -/
example : WellFormed (([[1]], 2, 5) : ArrayPartitionInstance) ∧
    arrayPartitionDec (bitEncode (([[1]], 2, 5) : ArrayPartitionInstance)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [arrayPartitionDec, bitDecode_bitEncode, too_many_parts_infeasible]

/-- The side length is the number of rows, so entries past it never count. -/
private theorem wide_feasible :
    ArrayPartitionFeasible (([[1, 9]], 1, 1) : ArrayPartitionInstance) :=
  ⟨[0, 1], [0, 1], by unfold IsDividers; decide, by unfold IsDividers; decide, by decide⟩

/-- Well-formedness requires a square array, so the decision problem rejects the wide row. -/
example : ¬ WellFormed (([[1, 9]], 1, 1) : ArrayPartitionInstance) ∧
    arrayPartitionDec (bitEncode (([[1, 9]], 1, 1) : ArrayPartitionInstance)) = false := by
  have hw : ¬ WellFormed (([[1, 9]], 1, 1) : ArrayPartitionInstance) := by
    unfold WellFormed; decide
  exact ⟨hw, by simp [arrayPartitionDec, bitDecode_bitEncode, hw]⟩

/-- With zero parts the empty array has the divider list `[0]` and no blocks. -/
private theorem empty_zero_feasible :
    ArrayPartitionFeasible (([], 0, 0) : ArrayPartitionInstance) :=
  ⟨[0], [0], by unfold IsDividers; decide, by unfold IsDividers; decide, by decide⟩

/-- Well-formedness requires at least one part, so the decision problem rejects it. -/
example : ¬ WellFormed (([], 0, 0) : ArrayPartitionInstance) ∧
    arrayPartitionDec (bitEncode (([], 0, 0) : ArrayPartitionInstance)) = false := by
  have hw : ¬ WellFormed (([], 0, 0) : ArrayPartitionInstance) := by unfold WellFormed; decide
  exact ⟨hw, by simp [arrayPartitionDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : arrayPartitionDec [true] = false := by
  have h : bitDecode (α := ArrayPartitionInstance) [true] = none := rfl
  simp [arrayPartitionDec, h]

end MetaMathlibExt.Complexity.NPComplete.ArrayPartition
