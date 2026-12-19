/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# PRECEDENCE-CONSTRAINED MULTIPROCESSOR SCHEDULING is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), PRECEDENCE-CONSTRAINED
MULTIPROCESSOR SCHEDULING; J. D. Ullman, "NP-complete scheduling problems" (1975).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PrecedenceMultiprocessorSchedulingDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PrecedenceMultiprocessorScheduling

/-!
# PRECEDENCE-CONSTRAINED MULTIPROCESSOR SCHEDULING is NP-complete

Jobs with processing times and precedence constraints, `m` identical machines, and a deadline
`D`. The question is whether there are start times and a machine assignment meeting all
precedence constraints and the deadline, with no machine running two jobs at once (same-machine
non-overlap).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **PRECEDENCE-CONSTRAINED MULTIPROCESSOR SCHEDULING belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem_wanted precedenceMultiprocessorScheduling_mem_NP :
    precedenceMultiprocessorSchedulingDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to PRECEDENCE-CONSTRAINED MULTIPROCESSOR SCHEDULING.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), PRECEDENCE-CONSTRAINED MULTIPROCESSOR SCHEDULING; J. D. Ullman,
"NP-complete scheduling problems" (1975). -/
public theorem_wanted satDec_polyManyOneRed_precedenceMultiprocessorScheduling :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec precedenceMultiprocessorSchedulingDec

end MetaMathlibExt.Complexity.NPComplete.PrecedenceMultiprocessorScheduling
