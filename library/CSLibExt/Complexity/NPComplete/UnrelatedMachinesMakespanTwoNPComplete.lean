/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnrelatedMachinesMakespanTwoDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.UnrelatedMachinesMakespanTwo
import CSLibExt.Complexity.NPComplete.UnrelatedMachinesMakespanTwoMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# UNRELATED PARALLEL MACHINES WITH MAKESPAN 2 is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnrelatedMachinesMakespanTwo

/-- **UNRELATED PARALLEL MACHINES WITH MAKESPAN 2 is NP-complete.** The decision problem belongs to
NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction. -/
public theorem unrelatedMachinesMakespanTwo_npComplete :
    Cslib.Complexity.NPComplete unrelatedMachinesMakespanTwoDec :=
  Cslib.Complexity.NPComplete.mk unrelatedMachinesMakespanTwo_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_unrelatedMachinesMakespanTwo)

end MetaMathlibExt.Complexity.NPComplete.UnrelatedMachinesMakespanTwo
