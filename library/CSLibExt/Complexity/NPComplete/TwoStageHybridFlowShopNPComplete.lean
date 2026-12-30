/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoStageHybridFlowShopDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.TwoStageHybridFlowShopHardness
import CSLibExt.Complexity.NPComplete.TwoStageHybridFlowShopMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# Two-stage hybrid flow shop scheduling is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoStageHybridFlowShop

/-- The decision problem of bounding the makespan of a two-stage flow shop with two identical
machines at the first stage and one at the second belongs to NP. Every decision problem in NP
reduces to it by a polynomial-time many-one reduction.

Source: The module docstring referenced below is that of `TwoStageHybridFlowShopDefs`.
J. N. D. Gupta, "Two-stage, hybrid flowshop scheduling problem", Journal of the Operational
Research Society 39 (1988), 359-364, doi:10.1057/jors.1988.63 (the model; NP-completeness of the
two-stage problem with identical parallel machines at each stage).
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [SP12] PARTITION (NP-hardness of the restriction
stated here, by the reduction in the module docstring). -/
public theorem twoStageHybridFlowShop_npComplete :
    Cslib.Complexity.NPComplete twoStageHybridFlowShopDec :=
  Cslib.Complexity.NPComplete.mk twoStageHybridFlowShop_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_twoStageHybridFlowShop)

end MetaMathlibExt.Complexity.NPComplete.TwoStageHybridFlowShop
