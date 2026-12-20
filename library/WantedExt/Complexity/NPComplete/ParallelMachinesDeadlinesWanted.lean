/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# PARALLEL MACHINES WITH DEADLINES is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), PARALLEL MACHINE
SCHEDULING WITH DEADLINES.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ParallelMachinesDeadlinesDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ParallelMachinesDeadlines

/-!
# PARALLEL MACHINES WITH DEADLINES is NP-complete

Jobs with processing times and deadlines, and a number `m` of identical parallel machines. The
question is whether there are start times and machine assignments so that every job completes
by its deadline and no machine runs two jobs at once.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Membership in `Cslib.Complexity.NP` remains to be proved. The reduction from SAT is proved as
`satDec_polyManyOneRed_parallelMachinesDeadlines` in
`CSLibExt.Complexity.NPComplete.ParallelMachinesDeadlinesHardness`.
-/

/-- **PARALLEL MACHINES WITH DEADLINES belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted parallelMachinesDeadlines_mem_NP :
    parallelMachinesDeadlinesDec ∈ Cslib.Complexity.NP

end MetaMathlibExt.Complexity.NPComplete.ParallelMachinesDeadlines
