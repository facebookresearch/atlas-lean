/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeProcessorJobShopThreeJobsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.ThreeProcessorJobShopThreeJobsHardness
import CSLibExt.Complexity.NPComplete.ThreeProcessorJobShopThreeJobsMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# THREE-PROCESSOR JOB-SHOP SCHEDULING WITH THREE JOBS is NP-complete

## References

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman (1979), problem [SS18] JOB-SHOP SCHEDULING (the parent problem).
- Yu. N. Sotskov and N. V. Shakhlevich, "NP-hardness of shop-scheduling problems with three jobs",
  Discrete Applied Mathematics 59 (1995), 237-266, doi:10.1016/0166-218X(95)80004-N.
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, class `j_nop`, entry
  `J3|n=3|C_max` (minimal NP-hard in the ordinary sense, citing Sotskov and Shakhlevich 1995).
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorJobShopThreeJobs

/-- The decision problem THREE-PROCESSOR JOB-SHOP SCHEDULING WITH THREE JOBS belongs to NP, and
every decision problem in NP has a polynomial-time many-one reduction to it. -/
public theorem threeProcessorJobShopThreeJobs_npComplete :
    Cslib.Complexity.NPComplete threeProcessorJobShopThreeJobsDec :=
  Cslib.Complexity.NPComplete.mk threeProcessorJobShopThreeJobs_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_threeProcessorJobShopThreeJobs)

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorJobShopThreeJobs
