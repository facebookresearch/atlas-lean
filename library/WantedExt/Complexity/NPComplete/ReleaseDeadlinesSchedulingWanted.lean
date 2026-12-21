/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# SINGLE-MACHINE SCHEDULING WITH RELEASE TIMES AND DEADLINES is NP-complete

Source:
J. K. Lenstra, A. H. G. Rinnooy Kan, and P. Brucker, "Complexity of machine scheduling
problems", Annals of Discrete Mathematics 1 (1977), 343-362 (strong NP-hardness of
nonpreemptive 1|r_j|L_max; feasibility is L_max <= 0).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ReleaseDeadlinesSchedulingDefs
public import CSLibExt.Complexity.NPComplete.ReleaseDeadlinesSchedulingMemNP

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ReleaseDeadlinesScheduling

/-!
# SINGLE-MACHINE SCHEDULING WITH RELEASE TIMES AND DEADLINES is NP-complete

Jobs with processing times, release times, and deadlines, on a single nonpreemptive machine.
The question is whether there are start times with each job starting at or after its release,
completing by its deadline, and no two jobs overlapping.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Of the two halves of NP-completeness described in `WantedExt/README.md`, the module states the
polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed` from SAT
(`Cslib.CookLevin.satDec`). `releaseDeadlinesScheduling_mem_NP` is proved in
`CSLibExt.Complexity.NPComplete.ReleaseDeadlinesSchedulingMemNP`.
-/

/-- **SAT reduces to SINGLE-MACHINE SCHEDULING WITH RELEASE TIMES AND DEADLINES.** The reduction
is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: J. K. Lenstra, A. H. G. Rinnooy Kan, and P. Brucker,
"Complexity of machine scheduling problems", Annals of Discrete Mathematics 1 (1977), 343-362
(strong NP-hardness of nonpreemptive 1|r_j|L_max; feasibility is L_max <= 0). -/
public theorem_wanted satDec_polyManyOneRed_releaseDeadlinesScheduling :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec releaseDeadlinesSchedulingDec

end MetaMathlibExt.Complexity.NPComplete.ReleaseDeadlinesScheduling
