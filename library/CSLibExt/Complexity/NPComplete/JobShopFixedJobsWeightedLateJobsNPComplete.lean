/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.JobShopFixedJobsWeightedLateJobsDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.JobShopFixedJobsWeightedLateJobsSatDecPolyManyOneRedJobShopFixedJobsWeightedLateJobs
import CSLibExt.Complexity.NPComplete.JobShopFixedJobsWeightedLateJobsMemNP

/-!
# JOB SHOP WITH A FIXED NUMBER OF JOBS, WEIGHTED NUMBER OF LATE JOBS is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.JobShopFixedJobsWeightedLateJobs

/-- **JOB SHOP WITH A FIXED NUMBER OF JOBS, WEIGHTED NUMBER OF LATE JOBS is NP-complete.** For every
natural number `k ≥ 3`, the decision problem for exactly `k` jobs, on bitstrings, belongs to NP, and
every decision problem in NP has a polynomial-time many-one reduction to it.

Source: Yu. N. Sotskov and N. V. Shakhlevich, "NP-hardness of shop-scheduling problems with three
jobs", Discrete Applied Mathematics 59 (1995), 237-266, doi:10.1016/0166-218X(95)80004-N
(`J3|n=3|C_max`); M. Middendorf and V. G. Timkovsky, "Transversal graphs for partially ordered sets:
sequencing, merging and scheduling problems", Journal of Combinatorial Optimization 3 (1999),
417-435, doi:10.1023/A:1009827520712; P. Brucker and S. Knust, *Complexity results for scheduling
problems*, http://www2.informatik.uni-osnabrueck.de/knust/class/, class `j_nop` (job shop problems
without preemption): `J|prec;r_i;n=k|Σw_iU_i`, `J3|n=3|C_max`. -/
public theorem jobShopFixedJobsWeightedLateJobs_npComplete (k : ℕ) (hk : 3 ≤ k) :
    Cslib.Complexity.NPComplete (jobShopFixedJobsWeightedLateJobsDec k) :=
  Cslib.Complexity.NPComplete.mk (jobShopFixedJobsWeightedLateJobs_mem_NP k)
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      (satDec_polyManyOneRed_jobShopFixedJobsWeightedLateJobs k hk))

end MetaMathlibExt.Complexity.NPComplete.JobShopFixedJobsWeightedLateJobs
