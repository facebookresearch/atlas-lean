/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.Mahaney
public import CSLibExt.Complexity.NPComplete.RegisterSufficiencyForLoopsDefs
import CSLibExt.Complexity.NPComplete.RegisterSufficiencyForLoopsHardness
import CSLibExt.Complexity.NPComplete.RegisterSufficiencyForLoopsMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# REGISTER SUFFICIENCY FOR LOOPS is NP-complete

This module proves `registerSufficiencyForLoops_npComplete`: REGISTER SUFFICIENCY FOR LOOPS is
NP-complete.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RegisterSufficiencyForLoops

/-- **REGISTER SUFFICIENCY FOR LOOPS is NP-complete.** The decision problem REGISTER SUFFICIENCY
FOR LOOPS belongs to NP, and every decision problem $L$ in NP reduces to it by a polynomial-time
many-one reduction.

Source: Derived here from the repository page
`graph/roadmap/TheoryOfComputation/np-completeness/databases-and-concurrency/`
`storage-registers-and-deadlock/register-sufficiency-for-loops/`
`register-sufficiency-for-loops-is-np-com.md`,
which credits [M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory
of NP-Completeness* (problem [PO3] REGISTER SUFFICIENCY FOR LOOPS)][garey1979computers]
(not read; unverified), and [M. R. Garey, D. S. Johnson, G. L. Miller, and C. H. Papadimitriou,
*The complexity of coloring circular arcs and chords* (pp. 216–227)][garey1980circular]
(not read; unverified). -/
public theorem registerSufficiencyForLoops_npComplete :
    MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete registerSufficiencyForLoopsDec :=
  ⟨registerSufficiencyForLoops_mem_NP,
    Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_registerSufficiencyForLoops⟩

end MetaMathlibExt.Complexity.NPComplete.RegisterSufficiencyForLoops
