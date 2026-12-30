/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.IntegralFlowHomologousArcsDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.IntegralFlowHomologousArcsIntegralFlowHomologousArcsMemNP
import CSLibExt.Complexity.NPComplete.IntegralFlowHomologousArcsSatDecPolyManyOneRedIntegralFlowHomologousArcs

/-!
# INTEGRAL FLOW WITH HOMOLOGOUS ARCS is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.IntegralFlowHomologousArcs

/-- **INTEGRAL FLOW WITH HOMOLOGOUS ARCS is NP-complete:** the decision problem on bitstrings
belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [ND35] INTEGRAL FLOW WITH HOMOLOGOUS ARCS. S.
Sahni, "Computationally related problems", SIAM Journal on Computing 3 (1974), 262-279,
doi:10.1137/0203021 (Problem N(iii), Theorem 2.2). -/
public theorem integralFlowHomologousArcs_npComplete :
    Cslib.Complexity.NPComplete integralFlowHomologousArcsDec :=
  Cslib.Complexity.NPComplete.mk integralFlowHomologousArcs_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_integralFlowHomologousArcs)

end MetaMathlibExt.Complexity.NPComplete.IntegralFlowHomologousArcs
