/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CoupledTaskSchedulingDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.CoupledTaskSchedulingHardness
import CSLibExt.Complexity.NPComplete.CoupledTaskSchedulingMemNP

/-!
# COUPLED TASK SCHEDULING is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.CoupledTaskScheduling

/-- **COUPLED TASK SCHEDULING is NP-complete.** The decision problem on bitstrings belongs to NP,
and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: A. J. Orman and C. N. Potts, "On the complexity of coupled-task scheduling", Discrete
Applied Mathematics 72 (1997), 141-154, doi:10.1016/S0166-218X(96)00041-8. -/
public theorem coupledTaskScheduling_npComplete :
    Cslib.Complexity.NPComplete coupledTaskSchedulingDec :=
  Cslib.Complexity.NPComplete.mk coupledTaskScheduling_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_coupledTaskScheduling)

end MetaMathlibExt.Complexity.NPComplete.CoupledTaskScheduling
