/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ExpectedComponentSumZeroOneDefs

namespace MetaMathlibExt.Complexity.NPComplete.ExpectedComponentSumZeroOne

open MetaMathlibExt.Complexity.NPComplete.ExpectedComponentSum
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : ExpectedComponentSumInstance) :
    expectedComponentSumZeroOneDec (bitEncode i) = true ↔
      WellFormed i ∧ ExpectedComponentSumFeasible i := by
  simp [expectedComponentSumZeroOneDec, bitDecode_bitEncode]

/-- Two unit vectors in two groups score `2`. -/
example : expectedComponentSumZeroOneDec
    (bitEncode ((1, [[1], [1]], 2, 2) : ExpectedComponentSumInstance)) = true := by
  have hw : WellFormed ((1, [[1], [1]], 2, 2) : ExpectedComponentSumInstance) := by
    unfold WellFormed ExpectedComponentSum.WellFormed; decide
  have hf : ExpectedComponentSumFeasible ((1, [[1], [1]], 2, 2) : ExpectedComponentSumInstance) :=
    ⟨fun c => c, by decide, by decide⟩
  simp [expectedComponentSumZeroOneDec, bitDecode_bitEncode, hw, hf]

/-- One group of two unit vectors scores `2`, below the target `3`. -/
example : WellFormed ((1, [[1], [1]], 1, 3) : ExpectedComponentSumInstance) ∧
    expectedComponentSumZeroOneDec
      (bitEncode ((1, [[1], [1]], 1, 3) : ExpectedComponentSumInstance)) = false := by
  have hf : ¬ ExpectedComponentSumFeasible
      ((1, [[1], [1]], 1, 3) : ExpectedComponentSumInstance) := by
    unfold ExpectedComponentSumFeasible componentSum
    decide
  refine ⟨by unfold WellFormed ExpectedComponentSum.WellFormed; decide, ?_⟩
  simp [expectedComponentSumZeroOneDec, bitDecode_bitEncode, hf]

/-- The parent accepts the entry `2`, but the restriction to `0`/`1` entries rejects it. -/
example : ExpectedComponentSum.WellFormed ((1, [[2]], 1, 2) : ExpectedComponentSumInstance) ∧
    ExpectedComponentSumFeasible ((1, [[2]], 1, 2) : ExpectedComponentSumInstance) ∧
    expectedComponentSumZeroOneDec
      (bitEncode ((1, [[2]], 1, 2) : ExpectedComponentSumInstance)) = false := by
  have hw : ¬ WellFormed ((1, [[2]], 1, 2) : ExpectedComponentSumInstance) := by
    unfold WellFormed ExpectedComponentSum.WellFormed; decide
  exact ⟨by unfold ExpectedComponentSum.WellFormed; decide, ⟨fun c => c, by decide, by decide⟩,
    by simp [expectedComponentSumZeroOneDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : expectedComponentSumZeroOneDec [true] = false := by
  have h : bitDecode (α := ExpectedComponentSumInstance) [true] = none := rfl
  simp [expectedComponentSumZeroOneDec, h]

end MetaMathlibExt.Complexity.NPComplete.ExpectedComponentSumZeroOne
