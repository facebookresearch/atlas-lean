/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorNoWaitJobShopTotalCompletionTimeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.TwoProcessorNoWaitJobShopTotalCompletionTime
import CSLibExt.Complexity.NPComplete.TwoProcessorNoWaitJobShopTotalCompletionTimeMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# TWO-PROCESSOR NO-WAIT JOB-SHOP TOTAL COMPLETION TIME is NP-complete

## References

- H. Röck, "Some new results in flow shop scheduling", Zeitschrift für Operations Research 28
  (1984), 1-16, doi:10.1007/BF01919082 (the two-processor no-wait flow shop with total completion
  time, `F2|no-wait|∑ C_i`, is NP-hard in the strong sense; it is the special case of this problem
  in which every job has a task on processor 1 followed by a task on processor 2).
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, Universität Osnabrück,
  class table "Job-shop problems with nowait" (`J2|no-wait|∑ C_i`: minimal NP-hard in the strong
  sense, Röck (1984)).
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman (1979), problems [SS18] JOB-SHOP SCHEDULING and [SS16] NO-WAIT
  FLOW-SHOP SCHEDULING (definitions; the comment to [SS16] states the sum bound `K` and the
  no-wait versions of JOB-SHOP SCHEDULING).
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitJobShopTotalCompletionTime

/-- The decision problem TWO-PROCESSOR NO-WAIT JOB-SHOP TOTAL COMPLETION TIME belongs to NP, and
every decision problem in NP has a polynomial-time many-one reduction to it. -/
public theorem twoProcessorNoWaitJobShopTotalCompletionTime_npComplete :
    Cslib.Complexity.NPComplete twoProcessorNoWaitJobShopTotalCompletionTimeDec :=
  Cslib.Complexity.NPComplete.mk twoProcessorNoWaitJobShopTotalCompletionTime_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_twoProcessorNoWaitJobShopTotalCompletionTime)

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitJobShopTotalCompletionTime
