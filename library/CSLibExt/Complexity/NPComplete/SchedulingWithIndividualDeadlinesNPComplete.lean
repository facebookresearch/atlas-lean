/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SchedulingWithIndividualDeadlinesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.SchedulingWithIndividualDeadlinesHardness
import CSLibExt.Complexity.NPComplete.SchedulingWithIndividualDeadlinesMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# SCHEDULING WITH INDIVIDUAL DEADLINES is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.SchedulingWithIndividualDeadlines

/-- **SCHEDULING WITH INDIVIDUAL DEADLINES is NP-complete.** The decision problem belongs to NP, and
every decision problem in NP reduces to it by a polynomial-time many-one reduction. -/
public theorem schedulingWithIndividualDeadlines_npComplete :
    Cslib.Complexity.NPComplete schedulingWithIndividualDeadlinesDec :=
  Cslib.Complexity.NPComplete.mk schedulingWithIndividualDeadlines_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_schedulingWithIndividualDeadlines)

end MetaMathlibExt.Complexity.NPComplete.SchedulingWithIndividualDeadlines
