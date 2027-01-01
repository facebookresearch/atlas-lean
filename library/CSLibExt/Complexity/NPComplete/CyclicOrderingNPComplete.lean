/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.Mahaney
public import CSLibExt.Complexity.NPComplete.CyclicOrderingDefs
import CSLibExt.Complexity.NPComplete.CyclicOrderingMemNP
import CSLibExt.Complexity.NPComplete.CyclicOrderingSatDecPolyManyOneRedCyclicOrdering
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# CYCLIC ORDERING is NP-complete

This module proves `cyclicOrdering_npComplete`: CYCLIC ORDERING is NP-complete.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CyclicOrdering

/-- **CYCLIC ORDERING is NP-complete.** The decision problem CYCLIC ORDERING belongs to NP, and
every decision problem $L$ in NP has a polynomial-time many-one reduction to it.

It follows from `MetaMathlibExt.Complexity.NPComplete.CyclicOrdering.cyclicOrdering_mem_NP`
and `MetaMathlibExt.Complexity.NPComplete.CyclicOrdering.satDec_polyManyOneRed_cyclicOrdering`:
`Cslib.Complexity.NPHard.of_polyManyOneRed` carries the NP-hardness of SAT from
`Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete` along the reduction.

Source: derived here from the repository page `cyclic-ordering-np-complete.md` in
`graph/roadmap/TheoryOfComputation/np-completeness/satisfiability/`
(subfolder `constraint-satisfaction-problems/cyclic-ordering/`), which credits
[M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness* (problem [MS2] CYCLIC ORDERING)][garey1979computers] (not read; unverified)
and [Z. Galil and N. Megiddo, *Cyclic ordering is NP-complete*][galil1977cyclic]
(not read; unverified). -/
public theorem cyclicOrdering_npComplete :
    MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete cyclicOrderingDec :=
  ⟨cyclicOrdering_mem_NP,
    Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_cyclicOrdering⟩

end MetaMathlibExt.Complexity.NPComplete.CyclicOrdering
