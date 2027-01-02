/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.FixedStartTwoMachineTypesCostDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.FixedStartTwoMachineTypesCostHardness
import CSLibExt.Complexity.NPComplete.FixedStartTwoMachineTypesCostMemNP

/-!
# FIXED-START SCHEDULING ON TWO MACHINE TYPES, MACHINE COST is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.FixedStartTwoMachineTypesCost

/-- **FIXED-START SCHEDULING ON TWO MACHINE TYPES, MACHINE COST is NP-complete.** The decision
problem on bitstrings belongs to NP, and every decision problem in NP has a polynomial-time many-one
reduction to it.

Source: K. Nakajima, S. L. Hakimi and J. K. Lenstra, "Complexity results for scheduling tasks in
fixed intervals on two types of machines", SIAM Journal on Computing 11 (1982), 512-520,
doi:10.1137/0211040, Theorem 2. -/
public theorem fixedStartTwoMachineTypesCost_npComplete :
    Cslib.Complexity.NPComplete fixedStartTwoMachineTypesCostDec :=
  Cslib.Complexity.NPComplete.mk fixedStartTwoMachineTypesCost_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_fixedStartTwoMachineTypesCost)

end MetaMathlibExt.Complexity.NPComplete.FixedStartTwoMachineTypesCost
