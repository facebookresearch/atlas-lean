/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitFlowShopChainsLateJobsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.UnitFlowShopChainsLateJobs
import CSLibExt.Complexity.NPComplete.UnitFlowShopChainsLateJobsMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# TWO-MACHINE UNIT-TIME FLOW SHOP WITH CHAINS, LATE JOBS is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitFlowShopChainsLateJobs

/-- **TWO-MACHINE UNIT-TIME FLOW SHOP WITH CHAINS, LATE JOBS is NP-complete.** The decision problem
TWO-MACHINE UNIT-TIME FLOW SHOP WITH CHAINS, LATE JOBS belongs to NP, and every decision problem in
NP reduces to it by a polynomial-time many-one reduction.

In the three-field notation this is `F2|p_ij=1;chains|∑ U_i`. An instance gives jobs with due dates,
each with a unit-time operation on the first of two machines and then one on the second, precedence
constraints forming chains, and a bound `K`. The question is whether some feasible schedule has at
most `K` late jobs. Numbers are written in binary, and bitstrings that decode to no well-formed
instance are no-instances.

Source: P. Brucker and S. Knust, "Complexity results for single-machine problems with positive
finish-start time-lags", Computing 63 (1999), 299-316, doi:10.1007/s006070050036. P. Brucker and S.
Knust, *Complexity results for scheduling problems*, online classification, class `f_nop` (flow-shop
problems without preemption), Universität Osnabrück (last update 2006). -/
public theorem unitFlowShopChainsLateJobs_npComplete :
    Cslib.Complexity.NPComplete unitFlowShopChainsLateJobsDec :=
  Cslib.Complexity.NPComplete.mk unitFlowShopChainsLateJobs_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_unitFlowShopChainsLateJobs)

end MetaMathlibExt.Complexity.NPComplete.UnitFlowShopChainsLateJobs
