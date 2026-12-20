/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ReleaseDeadlinesSchedulingDefs

namespace MetaMathlibExt.Complexity.NPComplete.ReleaseDeadlinesScheduling

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is feasible; it has no
well-formedness condition. -/
example (i : ReleaseDeadlinesSchedulingInstance) :
    releaseDeadlinesSchedulingDec (bitEncode i) = true ↔
      ReleaseDeadlinesSchedulingFeasible i := by
  simp [releaseDeadlinesSchedulingDec, bitDecode_bitEncode]

/-- Two unit jobs released at `0` with deadlines `1` and `2`. -/
private abbrev twoJobs (d : ℕ) : ReleaseDeadlinesSchedulingInstance := [(1, 0, 1), (1, 0, d)]

/-- Start times `0` and `1` meet both deadlines when the second is `2`. -/
private theorem twoJobs_two_feasible : ReleaseDeadlinesSchedulingFeasible (twoJobs 2) :=
  ⟨[0, 1], rfl, by decide, by decide⟩

/-- With both deadlines `1`, both unit jobs would have to run in `[0, 1)`. -/
private theorem twoJobs_one_infeasible : ¬ ReleaseDeadlinesSchedulingFeasible (twoJobs 1) := by
  rintro ⟨st, -, hb, hd⟩
  have h0 := hb 0 (by decide)
  have h1 := hb 1 (by decide)
  have h01 := hd 0 (by decide) 1 (by decide) (by decide)
  simp at h0 h1 h01
  omega

/-- The decision problem accepts the encoding of `twoJobs 2`. -/
example : releaseDeadlinesSchedulingDec (bitEncode (twoJobs 2)) = true := by
  simp [releaseDeadlinesSchedulingDec, bitDecode_bitEncode, twoJobs_two_feasible]

/-- It rejects the encoding of `twoJobs 1`. -/
example : releaseDeadlinesSchedulingDec (bitEncode (twoJobs 1)) = false := by
  simp [releaseDeadlinesSchedulingDec, bitDecode_bitEncode, twoJobs_one_infeasible]

/-- A single job whose window `[1, 2)` is shorter than its processing time `2` is infeasible. -/
example : ¬ ReleaseDeadlinesSchedulingFeasible [(2, 1, 2)] := by
  rintro ⟨st, -, hb, -⟩
  have h0 := hb 0 (by decide)
  simp at h0
  omega

/-- The empty instance is feasible, with the empty list of start times. -/
example : releaseDeadlinesSchedulingDec (bitEncode ([] : ReleaseDeadlinesSchedulingInstance)) =
    true := by
  have hf : ReleaseDeadlinesSchedulingFeasible [] := ⟨[], rfl, by simp, by simp⟩
  simp [releaseDeadlinesSchedulingDec, bitDecode_bitEncode, hf]

/-- A job of processing time `0` fits in a window of length `0`. -/
example : ReleaseDeadlinesSchedulingFeasible [(0, 3, 3)] := ⟨[3], rfl, by decide, by decide⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : releaseDeadlinesSchedulingDec [true] = false := by
  have h : bitDecode (α := ReleaseDeadlinesSchedulingInstance) [true] = none := rfl
  simp [releaseDeadlinesSchedulingDec, h]

end MetaMathlibExt.Complexity.NPComplete.ReleaseDeadlinesScheduling
