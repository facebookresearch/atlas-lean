/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeProcessorJobShopThreeJobsMeanFlowTimeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.ThreeProcessorJobShopThreeJobsMeanFlowTimeHardness
import CSLibExt.Complexity.NPComplete.ThreeProcessorJobShopThreeJobsMeanFlowTimeMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# THREE-PROCESSOR JOB-SHOP MEAN FLOW TIME WITH THREE JOBS is NP-complete

## References

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman (1979), problem [SS18] JOB-SHOP SCHEDULING (the parent problem).
- Yu. N. Sotskov and N. V. Shakhlevich, "NP-hardness of shop-scheduling problems with three jobs",
  Discrete Applied Mathematics 59 (1995), 237-266, doi:10.1016/0166-218X(95)80004-N.
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, class `j_nop`, entry
  `J3|n=3|ΣC_i` (minimal NP-hard in the ordinary sense, citing Sotskov and Shakhlevich 1995).
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorJobShopThreeJobsMeanFlowTime

/-- The decision problem THREE-PROCESSOR JOB-SHOP MEAN FLOW TIME WITH THREE JOBS belongs to NP,
and every decision problem in NP has a polynomial-time many-one reduction to it. -/
public theorem threeProcessorJobShopThreeJobsMeanFlowTime_npComplete :
    Cslib.Complexity.NPComplete threeProcessorJobShopThreeJobsMeanFlowTimeDec :=
  Cslib.Complexity.NPComplete.mk threeProcessorJobShopThreeJobsMeanFlowTime_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_threeProcessorJobShopThreeJobsMeanFlowTime)

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorJobShopThreeJobsMeanFlowTime
