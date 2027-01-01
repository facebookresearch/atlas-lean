/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.F3UnitChainsLateJobsDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.F3UnitChainsLateJobsHardness
import CSLibExt.Complexity.NPComplete.F3UnitChainsLateJobsMemNP

/-!
# THREE-MACHINE UNIT-TIME FLOW SHOP WITH CHAINS, MINIMIZING LATE JOBS is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.F3UnitChainsLateJobs

/-- **THREE-MACHINE UNIT-TIME FLOW SHOP WITH CHAINS, MINIMIZING LATE JOBS is NP-complete.** The
decision problem on bitstrings belongs to NP, and every decision problem in NP has a polynomial-time
many-one reduction to it.

Source: P. Brucker and S. Knust, "Complexity results for single-machine problems with positive
finish-start time-lags", Computing 63 (1999), 299-316, doi:10.1007/s006070050036; P. Brucker and
S. Knust, *Complexity results for scheduling problems*, class "Flow-shop problems without
preemption" (University of Osnabrück, http://www2.informatik.uni-osnabrueck.de/knust/class/),
problem `F3|p_ij=1;chains|ΣU_i`. -/
public theorem f3UnitChainsLateJobs_npComplete :
    Cslib.Complexity.NPComplete f3UnitChainsLateJobsDec :=
  Cslib.Complexity.NPComplete.mk f3UnitChainsLateJobs_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_f3UnitChainsLateJobs)

end MetaMathlibExt.Complexity.NPComplete.F3UnitChainsLateJobs
