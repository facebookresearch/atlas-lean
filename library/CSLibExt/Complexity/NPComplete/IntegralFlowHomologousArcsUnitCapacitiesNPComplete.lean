/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.IntegralFlowHomologousArcsUnitCapacitiesDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.IntegralFlowHomologousArcsUnitCapacitiesHardness
import CSLibExt.Complexity.NPComplete.IntegralFlowHomologousArcsUnitCapacitiesIntegralFlowHomologousArcsUnitCapacitiesMemNP

/-!
# INTEGRAL FLOW WITH HOMOLOGOUS ARCS AND UNIT CAPACITIES is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.IntegralFlowHomologousArcsUnitCapacities

/-- **INTEGRAL FLOW WITH HOMOLOGOUS ARCS AND UNIT CAPACITIES is NP-complete:** the decision
problem on bitstrings belongs to NP, and every decision problem in NP has a polynomial-time
many-one reduction to it.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [ND35] INTEGRAL FLOW WITH HOMOLOGOUS ARCS, p.
215. S. Even, A. Itai and A. Shamir, "On the complexity of timetable and multicommodity flow
problems", SIAM Journal on Computing 5 (1976), 691-703, doi:10.1137/0205048. -/
public theorem integralFlowHomologousArcsUnitCapacities_npComplete :
    Cslib.Complexity.NPComplete integralFlowHomologousArcsUnitCapacitiesDec :=
  Cslib.Complexity.NPComplete.mk integralFlowHomologousArcsUnitCapacities_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_integralFlowHomologousArcsUnitCapacities)

end MetaMathlibExt.Complexity.NPComplete.IntegralFlowHomologousArcsUnitCapacities
