/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.IntegralMultiCommodityFlowTreesDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.IntegralMultiCommodityFlowTreesHardness
import CSLibExt.Complexity.NPComplete.IntegralMultiCommodityFlowTreesMemNP

/-!
# INTEGRAL K-MULTICOMMODITY FLOW ON TREES is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.IntegralMultiCommodityFlowTrees

/-- **INTEGRAL K-MULTICOMMODITY FLOW ON TREES is NP-complete:** the decision problem on
bitstrings belongs to NP, and every decision problem in NP has a polynomial-time many-one
reduction to it.

Source: P. Crescenzi and V. Kann, *A compendium of NP optimization problems*, problem MAXIMUM
INTEGRAL K-MULTICOMMODITY FLOW ON TREES. N. Garg, V. V. Vazirani and M. Yannakakis, "Primal-dual
approximation algorithms for integral flow and multicut in trees", Algorithmica 18 (1997), 3-20,
doi:10.1007/BF02523685. -/
public theorem integralMultiCommodityFlowTrees_npComplete :
    Cslib.Complexity.NPComplete integralMultiCommodityFlowTreesDec :=
  Cslib.Complexity.NPComplete.mk integralMultiCommodityFlowTrees_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_integralMultiCommodityFlowTrees)

end MetaMathlibExt.Complexity.NPComplete.IntegralMultiCommodityFlowTrees
