/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeProcessorJobShopTwoTasksDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.ThreeProcessorJobShopTwoTasksHardness
import CSLibExt.Complexity.NPComplete.ThreeProcessorJobShopTwoTasksMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# THREE-PROCESSOR JOB-SHOP SCHEDULING WITH AT MOST TWO TASKS PER JOB is NP-complete

## References

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman (1979), p. 242, problem [SS18] JOB-SHOP SCHEDULING, comment.
- T. Gonzalez and S. Sahni, "Flowshop and jobshop schedules: complexity and approximation",
  Operations Research 26 (1978), 36-52, doi:10.1287/opre.26.1.36.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorJobShopTwoTasks

/-- The decision problem THREE-PROCESSOR JOB-SHOP SCHEDULING WITH AT MOST TWO TASKS PER JOB
belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it. -/
public theorem threeProcessorJobShopTwoTasks_npComplete :
    Cslib.Complexity.NPComplete threeProcessorJobShopTwoTasksDec :=
  Cslib.Complexity.NPComplete.mk threeProcessorJobShopTwoTasks_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_threeProcessorJobShopTwoTasks)

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorJobShopTwoTasks
