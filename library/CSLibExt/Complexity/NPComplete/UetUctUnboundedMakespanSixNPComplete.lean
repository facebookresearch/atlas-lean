/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UetUctUnboundedMakespanSixDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.UetUctUnboundedMakespanSix
import CSLibExt.Complexity.NPComplete.UetUctUnboundedMakespanSixMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# UET-UCT SCHEDULING ON UNBOUNDEDLY MANY PROCESSORS WITH MAKESPAN AT MOST 6 is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.UetUctUnboundedMakespanSix

/-- **UET-UCT SCHEDULING ON UNBOUNDEDLY MANY PROCESSORS WITH MAKESPAN AT MOST 6 is NP-complete.**
The decision problem belongs to NP, and every decision problem in NP reduces to it by a
polynomial-time many-one reduction. -/
public theorem uetUctUnboundedMakespanSix_npComplete :
    Cslib.Complexity.NPComplete uetUctUnboundedMakespanSixDec :=
  Cslib.Complexity.NPComplete.mk uetUctUnboundedMakespanSix_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_uetUctUnboundedMakespanSix)

end MetaMathlibExt.Complexity.NPComplete.UetUctUnboundedMakespanSix
