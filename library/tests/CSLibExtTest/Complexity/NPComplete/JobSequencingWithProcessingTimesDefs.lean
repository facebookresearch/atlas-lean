/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.JobSequencingWithProcessingTimesDefs
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.JobSequencingWithProcessingTimes

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Two unit jobs of profits `5` and `3`, the second with deadline `d`; profit bound `8`. -/
private abbrev twoJobs (d : ℕ) : JobSequencingWithProcessingTimesInstance :=
  ([(1, 1, 5), (1, d, 3)], 8)

/-- The decision problem accepts an encoding exactly when the instance is feasible; it has no
well-formedness condition. -/
example (i : JobSequencingWithProcessingTimesInstance) :
    jobSequencingWithProcessingTimesDec (bitEncode i) = true ↔
      JobSequencingWithProcessingTimesFeasible i := by
  simp [jobSequencingWithProcessingTimesDec, bitDecode_bitEncode]

/-- Job `0` finishes at `1` and job `1` at `2`, meeting deadline `2`: profit `8`. -/
private theorem twoJobs_feasible : JobSequencingWithProcessingTimesFeasible (twoJobs 2) :=
  ⟨[0, 1], by decide, by decide, by decide, by decide⟩

/-- With both deadlines `1` only one job can finish in time, and profit `8` needs both. -/
private theorem twoJobs_infeasible :
    ¬ JobSequencingWithProcessingTimesFeasible (twoJobs 1) := by
  rintro ⟨order, hnd, hidx, hK, hdl⟩
  rcases order with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
  · simp at hK
  · have ha := hidx a (by simp)
    change a < 2 at ha
    interval_cases a <;> revert hK <;> decide
  · have ha := hidx a (by simp)
    have hb := hidx b (by simp)
    change a < 2 at ha
    change b < 2 at hb
    have hab : a ≠ b := by simpa using hnd
    have h := hdl 1 (by simp)
    revert h
    interval_cases a <;> interval_cases b <;> first | exact absurd rfl hab | decide
  · have ha := hidx a (by simp)
    have hb := hidx b (by simp)
    have hc := hidx c (by simp)
    change a < 2 at ha
    change b < 2 at hb
    change c < 2 at hc
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    omega

/-- The deadlines bind in the chosen order: running job `1` (deadline `2`) first and job `0`
(deadline `1`) second misses job `0`'s deadline. -/
example : ¬ ∀ t < 2,
    (([1, 0].take (t + 1)).map (fun j => ((twoJobs 2).1.getD j (0, 0, 0)).1)).sum ≤
      ((twoJobs 2).1.getD ([1, 0].getD t 0) (0, 0, 0)).2.1 := by
  decide

/-- The bound `0` is met by selecting no job. -/
example : JobSequencingWithProcessingTimesFeasible ([(5, 1, 1)], 0) :=
  ⟨[], by decide, by decide, by decide, by decide⟩

/-- The decision problem accepts the encoding of `twoJobs 2`. -/
example : jobSequencingWithProcessingTimesDec (bitEncode (twoJobs 2)) = true := by
  simp [jobSequencingWithProcessingTimesDec, bitDecode_bitEncode, twoJobs_feasible]

/-- It rejects the encoding of `twoJobs 1`. -/
example : jobSequencingWithProcessingTimesDec (bitEncode (twoJobs 1)) = false := by
  simp [jobSequencingWithProcessingTimesDec, bitDecode_bitEncode, twoJobs_infeasible]

/-- With no well-formedness condition, degenerate jobs are accepted: a job of processing time
`0` and deadline `0` meets its deadline. -/
example : jobSequencingWithProcessingTimesDec
    (bitEncode (([(0, 0, 4)], 4) : JobSequencingWithProcessingTimesInstance)) = true := by
  have hf : JobSequencingWithProcessingTimesFeasible ([(0, 0, 4)], 4) :=
    ⟨[0], by decide, by decide, by decide, by decide⟩
  simp [jobSequencingWithProcessingTimesDec, bitDecode_bitEncode, hf]

/-- A selected index must name a job, and the selection cannot repeat a job. -/
example : ¬ JobSequencingWithProcessingTimesFeasible ([(1, 9, 5)], 10) := by
  rintro ⟨order, hnd, hidx, hK, -⟩
  rcases order with _ | ⟨a, _ | ⟨b, l⟩⟩
  · simp at hK
  · have ha := hidx a (by simp)
    change a < 1 at ha
    interval_cases a
    revert hK; decide
  · have ha := hidx a (by simp)
    have hb := hidx b (by simp)
    change a < 1 at ha
    change b < 1 at hb
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    omega

/-- A lone continuation bit is a truncated instance encoding. -/
example : jobSequencingWithProcessingTimesDec [true] = false := by
  have h : bitDecode (α := JobSequencingWithProcessingTimesInstance) [true] = none := rfl
  simp [jobSequencingWithProcessingTimesDec, h]

end MetaMathlibExt.Complexity.NPComplete.JobSequencingWithProcessingTimes
