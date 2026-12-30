/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UndirectedTwoCommodityIntegralFlowDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.UndirectedTwoCommodityIntegralFlowHardness
import CSLibExt.Complexity.NPComplete.UndirectedTwoCommodityIntegralFlowMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# UNDIRECTED TWO-COMMODITY INTEGRAL FLOW is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.UndirectedTwoCommodityIntegralFlow

/-- **UNDIRECTED TWO-COMMODITY INTEGRAL FLOW is NP-complete.** The decision problem UNDIRECTED
TWO-COMMODITY INTEGRAL FLOW belongs to NP, and every decision problem in NP has a polynomial-time
many-one reduction to it.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [ND39] UNDIRECTED TWO-COMMODITY INTEGRAL FLOW; S.
Even, A. Itai, and A. Shamir, "On the complexity of timetable and multicommodity flow problems",
SIAM Journal on Computing 5 (1976), 691-703, doi:10.1137/0205048. -/
public theorem undirectedTwoCommodityIntegralFlow_npComplete :
    Cslib.Complexity.NPComplete undirectedTwoCommodityIntegralFlowDec :=
  Cslib.Complexity.NPComplete.mk undirectedTwoCommodityIntegralFlow_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_undirectedTwoCommodityIntegralFlow)

end MetaMathlibExt.Complexity.NPComplete.UndirectedTwoCommodityIntegralFlow
