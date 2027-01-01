/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoDedicatedProcessorPrecedenceSchedulingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.TwoDedicatedProcessorPrecedenceSchedulingHardness
import CSLibExt.Complexity.NPComplete.TwoDedicatedProcessorPrecedenceSchedulingTwoDedicatedProcessorPrecedenceSchedulingMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# TWO DEDICATED PROCESSORS WITH PRECEDENCE AND UNIT TASKS is NP-complete

## References

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman (1979), problem [SS9] PRECEDENCE CONSTRAINED SCHEDULING, p. 239
  (comment), citing D. K. Goyal, "Scheduling processor bound systems", Technical Report, Computer
  Science Department, Washington State University (1976) (not available to this formalization).
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoDedicatedProcessorPrecedenceScheduling

/-- The decision problem TWO DEDICATED PROCESSORS WITH PRECEDENCE AND UNIT TASKS belongs to NP,
and every decision problem in NP has a polynomial-time many-one reduction to it. -/
public theorem twoDedicatedProcessorPrecedenceScheduling_npComplete :
    Cslib.Complexity.NPComplete twoDedicatedProcessorPrecedenceSchedulingDec :=
  Cslib.Complexity.NPComplete.mk twoDedicatedProcessorPrecedenceScheduling_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_twoDedicatedProcessorPrecedenceScheduling)

end MetaMathlibExt.Complexity.NPComplete.TwoDedicatedProcessorPrecedenceScheduling
