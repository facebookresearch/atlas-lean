/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UndirectedTwoCommodityIntegralFlowUnitCapacityDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.UndirectedTwoCommodityIntegralFlowUnitCapacityMemNP
import CSLibExt.Complexity.NPComplete.UndirectedTwoCommodityIntegralFlowUnitCapacitySatDecPolyManyOneRedUndirectedTwoCommodityIntegralFlowUnitCapacity
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# UNDIRECTED TWO-COMMODITY INTEGRAL FLOW remains NP-complete when every capacity is `1`
-/

namespace MetaMathlibExt.Complexity.NPComplete.UndirectedTwoCommodityIntegralFlowUnitCapacity

/-- **UNDIRECTED TWO-COMMODITY INTEGRAL FLOW remains NP-complete when every capacity is `1`.** The
restriction of the decision problem UNDIRECTED TWO-COMMODITY INTEGRAL FLOW to instances in which
every edge has capacity `1` belongs to NP, and every decision problem in NP has a polynomial-time
many-one reduction to it.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), p. 217, problem [ND39] UNDIRECTED TWO-COMMODITY INTEGRAL
FLOW, comment; S. Even, A. Itai, and A. Shamir, "On the complexity of timetable and multicommodity
flow problems", SIAM Journal on Computing 5 (1976), 691-703, doi:10.1137/0205048 (the reference
Garey and Johnson give for [ND39]). -/
public theorem undirectedTwoCommodityIntegralFlowUnitCapacity_npComplete :
    Cslib.Complexity.NPComplete unitCapacityDec :=
  Cslib.Complexity.NPComplete.mk undirectedTwoCommodityIntegralFlowUnitCapacity_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_undirectedTwoCommodityIntegralFlowUnitCapacity)

end MetaMathlibExt.Complexity.NPComplete.UndirectedTwoCommodityIntegralFlowUnitCapacity
