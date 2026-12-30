/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingPrecedenceZeroOrBoundDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingPrecedenceZeroOrBoundHardness
import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingPrecedenceZeroOrBoundMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# RESOURCE CONSTRAINED SCHEDULING with precedence and 0-or-B requirements is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.ResourceConstrainedSchedulingPrecedenceZeroOrBound

/-- **TWO-PROCESSOR ONE-RESOURCE SCHEDULING WITH PRECEDENCE AND ALL-OR-NOTHING REQUIREMENTS is
NP-complete.** The decision problem belongs to NP, and every decision problem in NP reduces to it by
a polynomial-time many-one reduction. -/
public theorem resourceConstrainedSchedulingPrecedenceZeroOrBound_npComplete :
    Cslib.Complexity.NPComplete resourceConstrainedSchedulingPrecedenceZeroOrBoundDec :=
  Cslib.Complexity.NPComplete.mk resourceConstrainedSchedulingPrecedenceZeroOrBound_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_resourceConstrainedSchedulingPrecedenceZeroOrBound)

end MetaMathlibExt.Complexity.NPComplete.ResourceConstrainedSchedulingPrecedenceZeroOrBound
