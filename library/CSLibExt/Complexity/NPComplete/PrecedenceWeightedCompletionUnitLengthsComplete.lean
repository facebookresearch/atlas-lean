/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PrecedenceWeightedCompletionUnitLengthsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.PrecedenceWeightedCompletionUnitLengths
import CSLibExt.Complexity.NPComplete.PrecedenceWeightedCompletionUnitLengthsMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# SINGLE-MACHINE PRECEDENCE SCHEDULING WITH UNIT LENGTHS, WEIGHTED COMPLETION TIME is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.PrecedenceWeightedCompletionUnitLengths

/-- **SINGLE-MACHINE PRECEDENCE SCHEDULING WITH UNIT LENGTHS, WEIGHTED COMPLETION TIME is
NP-complete.** The decision problem over bitstrings belongs to NP, and every decision problem in
NP has a polynomial-time many-one reduction to it.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), p. 237, problem [SS4] SEQUENCING TO MINIMIZE WEIGHTED
COMPLETION TIME, comment.

Source: J. K. Lenstra and A. H. G. Rinnooy Kan, "Complexity of scheduling under precedence
constraints", Operations Research 26 (1978), 22-35, doi:10.1287/opre.26.1.22. -/
public theorem precedenceWeightedCompletionUnitLengths_npComplete :
    Cslib.Complexity.NPComplete precedenceWeightedCompletionUnitLengthsDec :=
  Cslib.Complexity.NPComplete.mk precedenceWeightedCompletionUnitLengths_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_precedenceWeightedCompletionUnitLengths)

end MetaMathlibExt.Complexity.NPComplete.PrecedenceWeightedCompletionUnitLengths
