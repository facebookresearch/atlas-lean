/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.Mahaney
public import CSLibExt.Complexity.NPComplete.JobSequencingWithProcessingTimesDefs
import CSLibExt.Complexity.NPComplete.JobSequencingWithProcessingTimesHardness
import CSLibExt.Complexity.NPComplete.JobSequencingWithProcessingTimesMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# JOB SEQUENCING WITH DEADLINES, PROCESSING TIMES, AND PROFITS is NP-complete

This module proves `jobSequencingWithProcessingTimes_npComplete`: JOB SEQUENCING WITH DEADLINES,
PROCESSING TIMES, AND PROFITS is NP-complete.
-/

namespace MetaMathlibExt.Complexity.NPComplete.JobSequencingWithProcessingTimes

/-- **JOB SEQUENCING WITH DEADLINES, PROCESSING TIMES, AND PROFITS is NP-complete.** The decision
problem JOB SEQUENCING WITH DEADLINES, PROCESSING TIMES, AND PROFITS belongs to NP, and every
decision problem $L$ in NP has a polynomial-time many-one reduction to it.

Source: derived here from the repository page `job-sequencing-with-processing-times-np.md` in
`graph/roadmap/TheoryOfComputation/np-completeness/scheduling/`
(subfolder `job-sequencing-with-deadlines-and-profits/`), which credits
[Michael R. Garey and David S. Johnson, *Computers and Intractability*
(SEQUENCING WITH DEADLINES AND PROFITS (arbitrary processing times))][garey1979computers]
(not read; unverified) and Richard M. Karp, "Reducibility among combinatorial problems" (1972)
(not read; unverified). -/
public theorem jobSequencingWithProcessingTimes_npComplete :
    MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete
      jobSequencingWithProcessingTimesDec :=
  ⟨jobSequencingWithProcessingTimes_mem_NP,
    Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_jobSequencingWithProcessingTimes⟩

end MetaMathlibExt.Complexity.NPComplete.JobSequencingWithProcessingTimes
