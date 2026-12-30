/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.JobSequencingWithProcessingTimesHardness
import CSLibExt.Computability.Complexity.Karp.SubsetSumCorrect

namespace MetaMathlibExt.Complexity.NPComplete.JobSequencingWithProcessingTimes

open BitstringEncoding Cslib.Complexity.Karp

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
    jobSequencingWithProcessingTimesDec :=
  satDec_polyManyOneRed_jobSequencingWithProcessingTimes

-- The fixed no-instance emitted by the earlier reduction must not become a zero target.
example : jobSequencingWithProcessingTimesDec (toJobs noSS) = false := by
  rw [noSS, toJobs_encode]
  simp [jobSequencingWithProcessingTimesDec, bitDecode_bitEncode,
    JobSequencingWithProcessingTimesFeasible]

-- No jobs are needed at target zero.
example : jobSequencingWithProcessingTimesDec (toJobs (encodeSS [] 0)) = true := by
  simp only [toJobs_encode, jobSequencingWithProcessingTimesDec, bitDecode_bitEncode,
    decide_eq_true_eq]
  exact ⟨[], by decide, by decide, by decide, by decide⟩

-- Equal values still give two different jobs, which can be selected together.
example (a : ℕ) : jobSequencingWithProcessingTimesDec (toJobs (encodeSS [a, a] (a + a))) =
    true := by
  simp only [toJobs_encode, jobSequencingWithProcessingTimesDec, bitDecode_bitEncode,
    decide_eq_true_eq, jobs_iff]
  exact ⟨[a, a], .refl _, by simp⟩

end MetaMathlibExt.Complexity.NPComplete.JobSequencingWithProcessingTimes
