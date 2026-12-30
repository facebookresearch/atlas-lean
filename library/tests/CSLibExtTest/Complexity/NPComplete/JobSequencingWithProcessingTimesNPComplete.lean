/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.JobSequencingWithProcessingTimesNPComplete
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# Tests for the NP-completeness of JOB SEQUENCING WITH DEADLINES, PROCESSING TIMES, AND PROFITS
-/

namespace CSLibExtTest.Complexity.NPComplete.JobSequencingWithProcessingTimesNPComplete

open MetaMathlibExt.Complexity.NPComplete.JobSequencingWithProcessingTimes

example : MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete
    jobSequencingWithProcessingTimesDec :=
  jobSequencingWithProcessingTimes_npComplete

-- The same as NP-completeness in the sense of `Cslib.Complexity.NPComplete`.
example : Cslib.Complexity.NPComplete jobSequencingWithProcessingTimesDec :=
  jobSequencingWithProcessingTimes_npComplete

-- Membership in NP and NP-hardness.
example : jobSequencingWithProcessingTimesDec ∈ Cslib.Complexity.NP :=
  jobSequencingWithProcessingTimes_npComplete.1

example : Cslib.Complexity.NPHard jobSequencingWithProcessingTimesDec :=
  jobSequencingWithProcessingTimes_npComplete.2

-- SAT reduces to the problem through NP-hardness.
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
    jobSequencingWithProcessingTimesDec :=
  jobSequencingWithProcessingTimes_npComplete.2 _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP

end CSLibExtTest.Complexity.NPComplete.JobSequencingWithProcessingTimesNPComplete
