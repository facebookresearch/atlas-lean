/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.Mahaney
public import CSLibExt.Complexity.NPComplete.NonTautologyDefs
import CSLibExt.Complexity.NPComplete.NonTautologyHardness
import CSLibExt.Complexity.NPComplete.NonTautologyMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# NON-TAUTOLOGY is NP-complete

This module proves `nonTautology_npComplete`: NON-TAUTOLOGY is NP-complete.
-/

namespace MetaMathlibExt.Complexity.NPComplete.NonTautology

/-- **NON-TAUTOLOGY is NP-complete.** The NON-TAUTOLOGY decision problem belongs to NP, and every
decision problem $L$ in NP has a polynomial-time many-one reduction to it.

Source: Derived here from the repository page
`graph/roadmap/TheoryOfComputation/np-completeness/satisfiability/`
`boolean-satisfiability-optimization-and-non-tautology/non-tautology/non-tautology-np-complete.md`,
which credits [M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory
of NP-Completeness* (problem [LO8] NON-TAUTOLOGY)][garey1979computers] (not read; unverified), and
[S. A. Cook, *The complexity of theorem-proving procedures* (pp. 151–158)][cook1971complexity]
(not read; unverified). -/
public theorem nonTautology_npComplete :
    MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete nonTautologyDec :=
  ⟨nonTautology_mem_NP,
    Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_nonTautology⟩

end MetaMathlibExt.Complexity.NPComplete.NonTautology
