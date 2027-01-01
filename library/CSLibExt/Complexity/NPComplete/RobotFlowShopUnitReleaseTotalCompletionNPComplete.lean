/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RobotFlowShopUnitReleaseTotalCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.RobotFlowShopUnitReleaseTotalCompletionHardness
import CSLibExt.Complexity.NPComplete.RobotFlowShopUnitReleaseTotalCompletionMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# TWO-MACHINE UNIT-TIME ROBOT FLOW SHOP WITH RELEASE DATES, TOTAL COMPLETION TIME is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopUnitReleaseTotalCompletion

/-- **TWO-MACHINE UNIT-TIME ROBOT FLOW SHOP WITH RELEASE DATES, TOTAL COMPLETION TIME is
NP-complete.** The decision problem on bitstrings belongs to NP, and every decision problem in
NP reduces to it by a polynomial-time many-one reduction.

Source: P. Brucker and S. Knust, *Complexity results for scheduling problems*, online
classification, class `f_1ro` (flow-shop problems with transportation times and a single
robot), Universität Osnabrück (last update 2004), entry `F2;R1|p_ij=1;t_i;r_i|ΣC_i` (minimal
NP-hard, strongly), citing S. Knust, *Shop-scheduling problems with transportation*, PhD
thesis, Universität Osnabrück, Fachbereich Mathematik/Informatik (1999) (the thesis text was
not available).

Source: robot model: J. Hurink and S. Knust, "Makespan minimization for flow-shop problems with
transportation times and a single robot", Discrete Applied Mathematics 112 (2001), 199-216,
doi:10.1016/S0166-218X(00)00316-4. -/
public theorem robotFlowShopUnitReleaseTotalCompletion_npComplete :
    Cslib.Complexity.NPComplete robotFlowShopUnitReleaseTotalCompletionDec :=
  Cslib.Complexity.NPComplete.mk robotFlowShopUnitReleaseTotalCompletion_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_robotFlowShopUnitReleaseTotalCompletion)

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopUnitReleaseTotalCompletion
