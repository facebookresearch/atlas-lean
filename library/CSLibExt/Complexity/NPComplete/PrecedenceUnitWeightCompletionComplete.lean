/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PrecedenceUnitWeightCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.PrecedenceUnitWeightCompletion
import CSLibExt.Complexity.NPComplete.PrecedenceUnitWeightCompletionSatDecPolyManyOneRedPrecedenceUnitWeightCompletion
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# SINGLE-MACHINE PRECEDENCE SCHEDULING WITH UNIT WEIGHTS, TOTAL COMPLETION TIME is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.PrecedenceUnitWeightCompletion

/-- **SINGLE-MACHINE PRECEDENCE SCHEDULING WITH UNIT WEIGHTS, TOTAL COMPLETION TIME is
NP-complete.** The decision problem over bitstrings belongs to NP, and every decision problem in
NP has a polynomial-time many-one reduction to it.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [SS4] SEQUENCING TO MINIMIZE WEIGHTED COMPLETION
TIME (comment: NP-complete in the strong sense and remains so even if all task weights are 1).

Source: J. K. Lenstra and A. H. G. Rinnooy Kan, "Complexity of scheduling under precedence
constraints", Operations Research 26 (1978), 22-35, doi:10.1287/opre.26.1.22.

Source: E. L. Lawler, "Sequencing jobs to minimize total weighted completion time subject to
precedence constraints", Annals of Discrete Mathematics 2 (1978), 75-90,
doi:10.1016/S0167-5060(08)70323-6. -/
public theorem precedenceUnitWeightCompletion_npComplete :
    Cslib.Complexity.NPComplete precedenceUnitWeightCompletionDec :=
  Cslib.Complexity.NPComplete.mk precedenceUnitWeightCompletion_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_precedenceUnitWeightCompletion)

end MetaMathlibExt.Complexity.NPComplete.PrecedenceUnitWeightCompletion
