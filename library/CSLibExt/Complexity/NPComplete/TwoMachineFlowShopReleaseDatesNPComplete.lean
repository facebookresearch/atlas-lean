/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoMachineFlowShopReleaseDatesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.TwoMachineFlowShopReleaseDatesHardness
import CSLibExt.Complexity.NPComplete.TwoMachineFlowShopReleaseDates
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# TWO-MACHINE FLOW SHOP WITH RELEASE DATES, MAKESPAN is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineFlowShopReleaseDates

/-- **TWO-MACHINE FLOW SHOP WITH RELEASE DATES, MAKESPAN is NP-complete.** The decision problem
on bitstrings belongs to NP, and every decision problem in NP reduces to it by a
polynomial-time many-one reduction.

Source: J. K. Lenstra, A. H. G. Rinnooy Kan and P. Brucker, "Complexity of machine scheduling
problems", Annals of Discrete Mathematics 1 (1977), 343-362, doi:10.1016/S0167-5060(08)70743-X.

Source: recorded in E. L. Lawler, J. K. Lenstra, A. H. G. Rinnooy Kan and D. B. Shmoys,
"Sequencing and scheduling: algorithms and complexity" (1989/1993), and in P. Brucker and S.
Knust, "Complexity results for scheduling problems" (minimal NP-hard `F2|r_i|C_max`). -/
public theorem twoMachineFlowShopReleaseDates_npComplete :
    Cslib.Complexity.NPComplete twoMachineFlowShopReleaseDatesDec :=
  Cslib.Complexity.NPComplete.mk twoMachineFlowShopReleaseDates_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_twoMachineFlowShopReleaseDates)

end MetaMathlibExt.Complexity.NPComplete.TwoMachineFlowShopReleaseDates
