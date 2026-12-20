/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# JOB SEQUENCING WITH DEADLINES, PROCESSING TIMES, AND PROFITS is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), SEQUENCING WITH DEADLINES
AND PROFITS (arbitrary processing times); R. M. Karp, "Reducibility among combinatorial
problems" (1972).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.JobSequencingWithProcessingTimesDefs
public import CSLibExt.Complexity.NPComplete.JobSequencingWithProcessingTimesMemNP

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.JobSequencingWithProcessingTimes

/-!
# JOB SEQUENCING WITH DEADLINES, PROCESSING TIMES, AND PROFITS is NP-complete

Jobs with processing times, deadlines, and profits, and a profit bound `K`. The question is
whether jobs can be selected and ordered arbitrarily (the witness is an ordering of job
indices, not the input order), each completing by its deadline, with total profit at least `K`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Of the two halves of NP-completeness described in `WantedExt/README.md`, the module states the
polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed` from SAT
(`Cslib.CookLevin.satDec`). `jobSequencingWithProcessingTimes_mem_NP` is proved in
`CSLibExt.Complexity.NPComplete.JobSequencingWithProcessingTimesMemNP`.
-/

/-- **SAT reduces to JOB SEQUENCING WITH DEADLINES, PROCESSING TIMES, AND PROFITS.** The reduction
is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), SEQUENCING WITH DEADLINES AND PROFITS (arbitrary processing times); R. M.
Karp, "Reducibility among combinatorial problems" (1972). -/
public theorem_wanted satDec_polyManyOneRed_jobSequencingWithProcessingTimes :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec jobSequencingWithProcessingTimesDec

end MetaMathlibExt.Complexity.NPComplete.JobSequencingWithProcessingTimes
