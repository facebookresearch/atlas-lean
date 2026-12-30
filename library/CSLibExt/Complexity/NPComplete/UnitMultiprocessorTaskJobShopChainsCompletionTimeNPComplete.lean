/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitMultiprocessorTaskJobShopChainsCompletionTimeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.UnitMultiprocessorTaskJobShopChainsCompletionTimeHardness
import CSLibExt.Complexity.NPComplete.UnitMultiprocessorTaskJobShopChainsCompletionTimeUnitMultiprocessorTaskJobShopChainsCompletionTimeMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# NP-completeness of `JMPT2|chains; p_ij = 1|∑ C_i`

## References

- V. G. Timkovsky, "Is a unit-time job shop not easier than identical parallel machines?",
  Discrete Applied Mathematics 85 (1998), 149-162, doi:10.1016/S0166-218X(98)00032-8 (`J2|chains,
  p_ij = 1|∑ C_j` is NP-hard in the strong sense).
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, online classification,
  class `mpt_shop` (shop problems with multiprocessor tasks), Universität Osnabrück, which lists
  `JMPT2|chains; p_ij = 1|∑ C_i` as minimal NP-hard in the strong sense, citing Timkovsky (1998).
- P. Brucker, *Scheduling Algorithms*, 5th ed., Springer (2007), doi:10.1007/978-3-540-69516-5,
  Chapter 11 (the multiprocessor-task model) and Section 1.3 (chains).
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitMultiprocessorTaskJobShopChainsCompletionTime

/-- The decision problem TWO-PROCESSOR UNIT-TIME MULTIPROCESSOR TASK JOB SHOP WITH CHAINS, TOTAL
COMPLETION TIME belongs to NP, and every decision problem in NP has a polynomial-time many-one
reduction to it. -/
public theorem unitMultiprocessorTaskJobShopChainsCompletionTime_npComplete :
    Cslib.Complexity.NPComplete unitMultiprocessorTaskJobShopChainsCompletionTimeDec :=
  Cslib.Complexity.NPComplete.mk unitMultiprocessorTaskJobShopChainsCompletionTime_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_unitMultiprocessorTaskJobShopChainsCompletionTime)

end MetaMathlibExt.Complexity.NPComplete.UnitMultiprocessorTaskJobShopChainsCompletionTime
