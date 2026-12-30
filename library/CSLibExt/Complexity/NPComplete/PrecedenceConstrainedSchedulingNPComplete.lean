/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingMemNP
import CSLibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingSatDecPolyManyOneRedPrecedenceConstrainedScheduling
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# PRECEDENCE CONSTRAINED SCHEDULING is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedScheduling

/-- **PRECEDENCE CONSTRAINED SCHEDULING is NP-complete.** The decision problem belongs to NP, and
every decision problem in NP reduces to it by a polynomial-time many-one reduction. -/
public theorem precedenceConstrainedScheduling_npComplete :
    Cslib.Complexity.NPComplete precedenceConstrainedSchedulingDec :=
  Cslib.Complexity.NPComplete.mk precedenceConstrainedScheduling_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_precedenceConstrainedScheduling)

end MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedScheduling
