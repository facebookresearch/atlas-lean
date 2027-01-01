/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlowDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlowHardness
import CSLibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlowMemNP

/-!
# DIRECTED TWO-COMMODITY INTEGRAL FLOW is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlow

/-- **DIRECTED TWO-COMMODITY INTEGRAL FLOW is NP-complete.**

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [ND38] DIRECTED TWO-COMMODITY INTEGRAL FLOW. S.
Even, A. Itai, and A. Shamir, "On the complexity of timetable and multicommodity flow problems",
SIAM Journal on Computing 5 (1976), 691-703, doi:10.1137/0205048. -/
public theorem directedTwoCommodityIntegralFlow_npComplete :
    Cslib.Complexity.NPComplete directedTwoCommodityIntegralFlowDec :=
  Cslib.Complexity.NPComplete.mk directedTwoCommodityIntegralFlow_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_directedTwoCommodityIntegralFlow)

end MetaMathlibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlow
