/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.JobSequencingWithProcessingTimesMemNP

/-!
# JOB SEQUENCING WITH DEADLINES, PROCESSING TIMES, AND PROFITS belongs to NP: tests

The theorem in the form stated for the problem, and two bit strings that read as the same job index,
of which only one is the canonical binary expansion.
-/

namespace CSLibExtTest.Complexity.NPComplete.JobSequencingWithProcessingTimesMemNP

open Computability
open MetaMathlibExt.Complexity.NPComplete.JobSequencingWithProcessingTimes

-- The theorem, in the form stated for the problem.
example : jobSequencingWithProcessingTimesDec ∈ Cslib.Complexity.NP :=
  jobSequencingWithProcessingTimes_mem_NP

-- The bit strings `[false, true]` and `[false]` both read as the index `2`, but only the first is
-- canonical.
example : decodeNat [false] = 2 ∧ encodeNat 2 = [false, true] := by
  decide

end CSLibExtTest.Complexity.NPComplete.JobSequencingWithProcessingTimesMemNP
