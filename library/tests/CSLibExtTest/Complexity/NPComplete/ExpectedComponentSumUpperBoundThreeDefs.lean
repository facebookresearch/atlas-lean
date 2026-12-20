/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ExpectedComponentSumUpperBoundThreeDefs

namespace MetaMathlibExt.Complexity.NPComplete.ExpectedComponentSumUpperBoundThree

open MetaMathlibExt.Complexity.NPComplete.ExpectedComponentSum
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Three unit vectors in one dimension. -/
private abbrev three (J : ℕ) : ExpectedComponentSumInstance := (1, [[1], [1], [1]], 3, J)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : ExpectedComponentSumInstance) :
    expectedComponentSumUpperBoundThreeDec (bitEncode i) = true ↔
      WellFormed i ∧ UpperBoundFeasible i := by
  simp [expectedComponentSumUpperBoundThreeDec, bitDecode_bitEncode]

/-- One vector per group scores `3`, within the upper bound `3`. -/
private theorem three3_feasible : UpperBoundFeasible (three 3) :=
  ⟨fun c => c, by decide, by decide⟩

/-- The decision problem accepts three unit vectors with upper bound `3`. -/
example : expectedComponentSumUpperBoundThreeDec (bitEncode (three 3)) = true := by
  have hw : WellFormed (three 3) := by
    unfold WellFormed ExpectedComponentSumZeroOne.WellFormed ExpectedComponentSum.WellFormed
    decide
  simp [expectedComponentSumUpperBoundThreeDec, bitDecode_bitEncode, hw, three3_feasible]

/-- Three groups for three vectors force one vector per group, scoring `3` above the bound `2`. -/
private theorem three2_infeasible : ¬ UpperBoundFeasible (three 2) := by
  unfold UpperBoundFeasible componentSum
  decide

/-- The decision problem rejects the well-formed upper bound `2`. -/
example : WellFormed (three 2) ∧
    expectedComponentSumUpperBoundThreeDec (bitEncode (three 2)) = false := by
  refine ⟨by
    unfold WellFormed ExpectedComponentSumZeroOne.WellFormed ExpectedComponentSum.WellFormed
    decide, ?_⟩
  simp [expectedComponentSumUpperBoundThreeDec, bitDecode_bitEncode, three2_infeasible]

/-- The bound is an upper bound here: score `3` meets bound `4`, while the parent's lower bound
`4` is out of reach. -/
example : UpperBoundFeasible (three 4) ∧ ¬ ExpectedComponentSumFeasible (three 4) := by
  refine ⟨⟨fun c => c, by decide, by decide⟩, ?_⟩
  unfold ExpectedComponentSumFeasible componentSum
  decide

/-- The restriction fixes three groups: two groups are rejected even when feasible. -/
example : UpperBoundFeasible ((1, [[1], [1]], 2, 5) : ExpectedComponentSumInstance) ∧
    expectedComponentSumUpperBoundThreeDec
      (bitEncode ((1, [[1], [1]], 2, 5) : ExpectedComponentSumInstance)) = false := by
  have hw : ¬ WellFormed ((1, [[1], [1]], 2, 5) : ExpectedComponentSumInstance) :=
    fun h => absurd h.2 (by decide)
  exact ⟨⟨fun c => c, by decide, by decide⟩,
    by simp [expectedComponentSumUpperBoundThreeDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: an entry `2` breaks the `0`/`1` condition inherited from the parent. -/
example : ¬ WellFormed ((1, [[2], [1], [1]], 3, 3) : ExpectedComponentSumInstance) := by
  unfold WellFormed ExpectedComponentSumZeroOne.WellFormed ExpectedComponentSum.WellFormed
  decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : expectedComponentSumUpperBoundThreeDec [true] = false := by
  have h : bitDecode (α := ExpectedComponentSumInstance) [true] = none := rfl
  simp [expectedComponentSumUpperBoundThreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.ExpectedComponentSumUpperBoundThree
