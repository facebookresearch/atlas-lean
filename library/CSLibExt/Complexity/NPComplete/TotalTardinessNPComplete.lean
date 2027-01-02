/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.Mahaney
public import CSLibExt.Complexity.NPComplete.TotalTardinessDefs
import CSLibExt.Complexity.NPComplete.TotalTardiness
import CSLibExt.Complexity.NPComplete.TotalTardinessMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# TOTAL TARDINESS is NP-complete

This module proves `totalTardiness_npComplete`: TOTAL TARDINESS is NP-complete.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TotalTardiness

/-- **TOTAL TARDINESS is NP-complete.** The TOTAL TARDINESS decision problem belongs to NP, and
every decision problem $L$ in NP has a polynomial-time many-one reduction to it.

Source: Derived here from the repository page
`graph/roadmap/TheoryOfComputation/np-completeness/scheduling/`
`total-tardiness-scheduling/total-tardiness-np-complete.md`,
which credits [M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory
of NP-Completeness* (TOTAL TARDINESS (1||sum T_j))][garey1979computers] (not read;
unverified).

The page also credits, with no full reference (no DOI or public link), Jianzhong Du and
Joseph Y.-T. Leung, *Minimizing total tardiness on one machine is NP-hard* (1990) (not read;
unverified). -/
public theorem totalTardiness_npComplete :
    MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete totalTardinessDec :=
  ⟨totalTardiness_mem_NP,
    Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_totalTardiness⟩

end MetaMathlibExt.Complexity.NPComplete.TotalTardiness
