/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SequencingWithReleaseTimesAndDeadlinesTwoValuesDefs

namespace MetaMathlibExt.Complexity.NPComplete.SequencingWithReleaseTimesAndDeadlinesTwoValues

open ReleaseDeadlinesScheduling
  (ReleaseDeadlinesSchedulingInstance ReleaseDeadlinesSchedulingFeasible)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : ReleaseDeadlinesSchedulingInstance) :
    sequencingWithReleaseTimesAndDeadlinesTwoValuesDec (bitEncode i) = true ↔
      WellFormed i ∧ ReleaseDeadlinesSchedulingFeasible i := by
  simp [sequencingWithReleaseTimesAndDeadlinesTwoValuesDec, bitDecode_bitEncode]

/-- Two unit jobs released at `0` with deadlines `1` and `d`. -/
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
example : sequencingWithReleaseTimesAndDeadlinesTwoValuesDec (bitEncode (twoJobs 2)) = true := by
  have hw : WellFormed (twoJobs 2) := by unfold WellFormed; decide
  simp [sequencingWithReleaseTimesAndDeadlinesTwoValuesDec, bitDecode_bitEncode, hw,
    twoJobs_two_feasible]

/-- It rejects the encoding of the well-formed instance `twoJobs 1`. -/
example : WellFormed (twoJobs 1) ∧
    sequencingWithReleaseTimesAndDeadlinesTwoValuesDec (bitEncode (twoJobs 1)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [sequencingWithReleaseTimesAndDeadlinesTwoValuesDec, bitDecode_bitEncode,
    twoJobs_one_infeasible]

/-- Malformed: three distinct deadlines. The underlying problem accepts the instance (start
times `0`, `1`, `2`). -/
example : ReleaseDeadlinesSchedulingFeasible [(1, 0, 1), (1, 0, 2), (1, 0, 3)] ∧
    ¬ WellFormed [(1, 0, 1), (1, 0, 2), (1, 0, 3)] ∧
    sequencingWithReleaseTimesAndDeadlinesTwoValuesDec
      (bitEncode ([(1, 0, 1), (1, 0, 2), (1, 0, 3)] : ReleaseDeadlinesSchedulingInstance)) =
      false := by
  have hw : ¬ WellFormed [(1, 0, 1), (1, 0, 2), (1, 0, 3)] := by unfold WellFormed; decide
  refine ⟨⟨[0, 1, 2], rfl, by decide, by decide⟩, hw, ?_⟩
  simp [sequencingWithReleaseTimesAndDeadlinesTwoValuesDec, bitDecode_bitEncode, hw]

/-- Malformed: three distinct release times. -/
example : ¬ WellFormed [(1, 0, 9), (1, 1, 9), (1, 2, 9)] := by unfold WellFormed; decide

/-- Two release times and two deadlines are allowed, repeated values counted once. -/
example : WellFormed [(1, 0, 4), (1, 2, 4), (1, 0, 5)] := by unfold WellFormed; decide

/-- Malformed: a job of length `0`. -/
example : ¬ WellFormed [(0, 0, 1)] := by unfold WellFormed; decide

/-- Malformed: a deadline `0`. -/
example : ¬ WellFormed [(1, 0, 0)] := by unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : sequencingWithReleaseTimesAndDeadlinesTwoValuesDec [true] = false := by
  have h : bitDecode (α := ReleaseDeadlinesSchedulingInstance) [true] = none := rfl
  simp [sequencingWithReleaseTimesAndDeadlinesTwoValuesDec, h]

end MetaMathlibExt.Complexity.NPComplete.SequencingWithReleaseTimesAndDeadlinesTwoValues
