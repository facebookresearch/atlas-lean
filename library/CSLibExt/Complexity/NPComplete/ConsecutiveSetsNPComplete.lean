/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ConsecutiveSetsMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.ConsecutiveSetsHardness

/-!
# CONSECUTIVE SETS is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.ConsecutiveSets

/-- **CONSECUTIVE SETS is NP-complete.** The decision problem CONSECUTIVE SETS on bitstrings belongs
to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Sources:
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman (1979), problem [SR18] CONSECUTIVE SETS.
- L. T. Kou, "Polynomial complete consecutive information retrieval problems", SIAM Journal on
  Computing 6 (1977), 67-75, doi:10.1137/0206004. -/
public theorem consecutiveSets_npComplete : Cslib.Complexity.NPComplete consecutiveSetsDec :=
  Cslib.Complexity.NPComplete.mk consecutiveSets_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_consecutiveSets)

end MetaMathlibExt.Complexity.NPComplete.ConsecutiveSets
