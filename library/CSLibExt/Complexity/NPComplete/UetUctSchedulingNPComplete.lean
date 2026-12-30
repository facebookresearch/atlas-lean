/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UetUctSchedulingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.UetUctScheduling
import CSLibExt.Complexity.NPComplete.UetUctSchedulingMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# UET-UCT SCHEDULING is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.UetUctScheduling

/-- **UET-UCT SCHEDULING is NP-complete.** The decision problem belongs to NP, and every decision
problem in NP reduces to it by a polynomial-time many-one reduction. -/
public theorem uetUctScheduling_npComplete : Cslib.Complexity.NPComplete uetUctSchedulingDec :=
  Cslib.Complexity.NPComplete.mk uetUctScheduling_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_uetUctScheduling)

end MetaMathlibExt.Complexity.NPComplete.UetUctScheduling
