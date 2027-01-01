/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesWeightedLateJobsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesWeightedLateJobsSatDecPolyManyOneRedRobotFlowShopThreeMachinesWeightedLateJobs
import CSLibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesWeightedLateJobsMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# THREE-MACHINE UNIT-TIME ROBOT FLOW SHOP, WEIGHTED NUMBER OF LATE JOBS is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesWeightedLateJobs

/-- **THREE-MACHINE UNIT-TIME ROBOT FLOW SHOP, WEIGHTED NUMBER OF LATE JOBS is NP-complete.**
The decision problem on bitstrings belongs to NP, and every decision problem in NP reduces to
it by a polynomial-time many-one reduction.

Source: S. Knust, *Shop-scheduling problems with transportation*, PhD thesis, Universität
Osnabrück (1999) (not available; the result is recorded by Brucker and Knust).

Source: P. Brucker and S. Knust, *Complexity results for scheduling problems*, class `f_1ro`
(flow-shop problems with transportation times and a single robot), entry
`F3;R1|p_ij=1;t_ik|Σw_iU_i` (minimal NP-hard in the ordinary sense, citing Knust 1999).

Source: J. Hurink and S. Knust, "Makespan minimization for flow-shop problems with
transportation times and a single robot", Discrete Applied Mathematics 112 (2001), 199-216,
doi:10.1016/S0166-218X(00)00316-4 (the robot model). -/
public theorem robotFlowShopThreeMachinesWeightedLateJobs_npComplete :
    Cslib.Complexity.NPComplete robotFlowShopThreeMachinesWeightedLateJobsDec :=
  Cslib.Complexity.NPComplete.mk robotFlowShopThreeMachinesWeightedLateJobs_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_robotFlowShopThreeMachinesWeightedLateJobs)

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesWeightedLateJobs
