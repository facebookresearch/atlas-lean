/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.WeakPartitionMemNP

/-! # Tests for WEAK PARTITION belonging to NP -/

namespace MetaMathlibExt.Complexity.NPComplete.WeakPartition

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode delimit)

-- The statement, with its exact type.
example : weakPartitionDec ∈ Cslib.Complexity.NP := weakPartition_mem_NP

-- As in the tests of `CSLibExtTest.Complexity.NPComplete.WeakPartitionDefs`.
/-- The sizes `1, 2, 3` are a yes-instance: `1 + 2 = 3`. -/
example : weakPartitionDec (bitEncode ([1, 2, 3] : List ℕ)) = true := by
  simp only [weakPartitionDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by unfold WellFormed; decide, {0, 1}, {2}, by decide, by decide, by decide, by decide⟩

-- As in the tests of `CSLibExtTest.Complexity.NPComplete.WeakPartitionDefs`.
/-- The sizes `1, 2, 4` are a no-instance: the sums of their nonempty sets are all different. -/
example : weakPartitionDec (bitEncode ([1, 2, 4] : List ℕ)) = false := by
  simp only [weakPartitionDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  unfold WellFormed WeakPartitionFeasible
  decide

/-- The size `0` makes `[0, 1, 1]` malformed, although `1, 1` balance. -/
example : weakPartitionDec (bitEncode ([0, 1, 1] : List ℕ)) = false := by
  simp only [weakPartitionDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  exact fun h => absurd (h.1 0 (by simp)) (by simp)

/-- One value written in two ways: the payload `[false]` decodes to `2`, as the canonical
`[false, true]` does. -/
example : bitDecode (α := List ℕ) (delimit [false] ++ bitEncode ([2] : List ℕ)) = some [2, 2] := by
  decide

/-- With that noncanonical payload the sizes `2, 2` are still a yes-instance. -/
example : weakPartitionDec (delimit [false] ++ bitEncode ([2] : List ℕ)) = true := by
  have h : bitDecode (α := List ℕ) (delimit [false] ++ bitEncode ([2] : List ℕ)) = some [2, 2] := by
    decide
  simp only [weakPartitionDec, h, decide_eq_true_eq]
  exact ⟨by unfold WellFormed; decide, {0}, {1}, by decide, by decide, by decide, by decide⟩

end MetaMathlibExt.Complexity.NPComplete.WeakPartition
