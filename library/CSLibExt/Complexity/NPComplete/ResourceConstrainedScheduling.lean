/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingDefs
import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingHardness
import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

public section

/-!
# RESOURCE CONSTRAINED SCHEDULING is NP-complete

`resourceConstrainedScheduling_npComplete` states that the decision problem RESOURCE CONSTRAINED
SCHEDULING (`resourceConstrainedSchedulingDec`) is NP-complete: it belongs to NP, and every decision
problem in NP has a polynomial-time many-one reduction to it.

## Implementation notes

The proof combines the four results that the theorem's docstring names.

## References

* M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman, 1979, problem [SS10] (not read; unverified)
* [M. R. Garey and D. S. Johnson, *Complexity results for multiprocessor scheduling under
  resource constraints* (not read; unverified)][garey1975complexity]
-/

namespace MetaMathlibExt.Complexity.NPComplete.ResourceConstrainedScheduling

/-- **RESOURCE CONSTRAINED SCHEDULING is NP-complete** (`Cslib.Complexity.NPComplete`). The
decision problem RESOURCE CONSTRAINED SCHEDULING (`resourceConstrainedSchedulingDec`) belongs to
NP, and every decision problem in NP has a polynomial-time many-one reduction to it. The proof
combines membership in NP (`resourceConstrainedScheduling_mem_NP`) and the reduction from SAT
(`satDec_polyManyOneRed_resourceConstrainedScheduling`) with the Cook–Levin theorem, that SAT is
NP-complete (`Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete`), and the transfer of
NP-hardness along polynomial-time many-one reductions (`Cslib.Complexity.NPHard.of_polyManyOneRed`).

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman, 1979, problem [SS10] (not read; unverified).

Source: [M. R. Garey and D. S. Johnson, *Complexity results for multiprocessor scheduling under
resource constraints* (not read; unverified)][garey1975complexity]. -/
public theorem resourceConstrainedScheduling_npComplete :
    Cslib.Complexity.NPComplete resourceConstrainedSchedulingDec :=
  ⟨resourceConstrainedScheduling_mem_NP,
    Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_resourceConstrainedScheduling⟩

end MetaMathlibExt.Complexity.NPComplete.ResourceConstrainedScheduling
