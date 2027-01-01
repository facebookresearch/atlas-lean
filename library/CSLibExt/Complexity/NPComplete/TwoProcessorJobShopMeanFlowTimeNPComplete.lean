/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorJobShopMeanFlowTimeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.TwoProcessorJobShopMeanFlowTimeHardness
import CSLibExt.Complexity.NPComplete.TwoProcessorJobShopMeanFlowTimeMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# TWO-PROCESSOR JOB-SHOP MEAN FLOW TIME is NP-complete

## References

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman (1979), problem [SS18] JOB-SHOP SCHEDULING (the parent problem)
  and problem [SS15] FLOW-SHOP SCHEDULING, p. 241 (comment: with a bound `K` on the sum of the
  completion times in place of the deadline, the problem is NP-complete in the strong sense even
  if `m = 2`).
- M. R. Garey, D. S. Johnson and R. Sethi, "The complexity of flowshop and jobshop scheduling",
  Mathematics of Operations Research 1 (1976), 117-129, doi:10.1287/moor.1.2.117.
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, class `j_nop`, entry
  `J2||ΣC_i` (minimal NP-hard in the strong sense, citing Garey, Johnson and Sethi 1976).
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorJobShopMeanFlowTime

/-- The decision problem TWO-PROCESSOR JOB-SHOP MEAN FLOW TIME belongs to NP, and every decision
problem in NP has a polynomial-time many-one reduction to it. -/
public theorem twoProcessorJobShopMeanFlowTime_npComplete :
    Cslib.Complexity.NPComplete twoProcessorJobShopMeanFlowTimeDec :=
  Cslib.Complexity.NPComplete.mk twoProcessorJobShopMeanFlowTime_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_twoProcessorJobShopMeanFlowTime)

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorJobShopMeanFlowTime
