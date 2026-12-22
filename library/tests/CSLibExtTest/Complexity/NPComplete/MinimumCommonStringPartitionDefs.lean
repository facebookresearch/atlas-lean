/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumCommonStringPartitionDefs

namespace MetaMathlibExt.Complexity.NPComplete.MinimumCommonStringPartition

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : MinimumCommonStringPartitionInstance) :
    minimumCommonStringPartitionDec (bitEncode i) = true ↔
      WellFormed i ∧ MinimumCommonStringPartitionFeasible i := by
  simp [minimumCommonStringPartitionDec, bitDecode_bitEncode]

/-- `A = 1 2`, `B = 2 1`, with the bound `K`. -/
private abbrev swap (K : ℕ) : MinimumCommonStringPartitionInstance := ([1, 2], [2, 1], K)

/-- The blocks `1` and `2` partition both strings. -/
private theorem swap_two_feasible : MinimumCommonStringPartitionFeasible (swap 2) :=
  ⟨[[1], [2]], [[2], [1]], rfl, rfl, List.Perm.swap _ _ _, le_rfl⟩

/-- One block is all of `A`, which is not `B`. -/
private theorem swap_one_infeasible : ¬ MinimumCommonStringPartitionFeasible (swap 1) := by
  rintro ⟨P, Q, hP, hQ, hperm, hlen⟩
  rcases P with _ | ⟨p, _ | ⟨p', P⟩⟩
  · simp at hP
  · rw [List.perm_singleton.mp hperm] at hQ
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hP hQ
    rw [hP] at hQ
    simp at hQ
  · simp at hlen

/-- The decision problem accepts the encoding of `swap 2`. -/
example : minimumCommonStringPartitionDec (bitEncode (swap 2)) = true := by
  have hw : WellFormed (swap 2) := List.Perm.swap _ _ _
  simp [minimumCommonStringPartitionDec, bitDecode_bitEncode, hw, swap_two_feasible]

/-- It rejects the encoding of the well-formed instance `swap 1`. -/
example : WellFormed (swap 1) ∧
    minimumCommonStringPartitionDec (bitEncode (swap 1)) = false := by
  refine ⟨List.Perm.swap _ _ _, ?_⟩
  simp [minimumCommonStringPartitionDec, bitDecode_bitEncode, swap_one_infeasible]

/-- Malformed: `1` and `2` are not permutations of each other. Every common partition makes
them so, so the feasibility predicate rejects this instance too. -/
example : ¬ WellFormed (([1], [2], 1) : MinimumCommonStringPartitionInstance) ∧
    minimumCommonStringPartitionDec (bitEncode (([1], [2], 1) :
      MinimumCommonStringPartitionInstance)) = false := by
  have hw : ¬ WellFormed (([1], [2], 1) : MinimumCommonStringPartitionInstance) := by
    unfold WellFormed; decide
  exact ⟨hw, by simp [minimumCommonStringPartitionDec, bitDecode_bitEncode, hw]⟩

/-- Empty blocks are allowed: `[[], [1, 2]]` is a partition of `1 2` into two blocks. -/
example : MinimumCommonStringPartitionFeasible (([1, 2], [1, 2], 2) :
    MinimumCommonStringPartitionInstance) :=
  ⟨[[], [1, 2]], [[], [1, 2]], rfl, rfl, List.Perm.refl _, le_rfl⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : minimumCommonStringPartitionDec [true] = false := by
  have h : bitDecode (α := MinimumCommonStringPartitionInstance) [true] = none := rfl
  simp [minimumCommonStringPartitionDec, h]

end MetaMathlibExt.Complexity.NPComplete.MinimumCommonStringPartition
