/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorPrecedenceSchedulingLengthsOneTwoDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.TwoProcessorPrecedenceSchedulingLengthsOneTwo
import CSLibExt.Complexity.NPComplete.TwoProcessorPrecedenceSchedulingLengthsOneTwoMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# TWO-PROCESSOR PRECEDENCE CONSTRAINED SCHEDULING WITH TASK LENGTHS 1 AND 2 is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorPrecedenceSchedulingLengthsOneTwo

/-- **TWO-PROCESSOR PRECEDENCE CONSTRAINED SCHEDULING WITH TASK LENGTHS 1 AND 2 is NP-complete.**
The decision problem belongs to NP, and every decision problem in NP reduces to it by a
polynomial-time many-one reduction. -/
public theorem twoProcessorPrecedenceSchedulingLengthsOneTwo_npComplete :
    Cslib.Complexity.NPComplete twoProcessorPrecedenceSchedulingLengthsOneTwoDec :=
  Cslib.Complexity.NPComplete.mk twoProcessorPrecedenceSchedulingLengthsOneTwo_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_twoProcessorPrecedenceSchedulingLengthsOneTwo)

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorPrecedenceSchedulingLengthsOneTwo
