/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.Mahaney
public import CSLibExt.Complexity.NPComplete.PeriodicEventSchedulingDefs
import CSLibExt.Complexity.NPComplete.PeriodicEventSchedulingHardness
import CSLibExt.Complexity.NPComplete.PeriodicEventSchedulingMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# PERIODIC EVENT SCHEDULING is NP-complete

This module proves `periodicEventScheduling_npComplete`: PERIODIC EVENT SCHEDULING is
NP-complete.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PeriodicEventScheduling

/-- **PERIODIC EVENT SCHEDULING is NP-complete.** The decision problem PERIODIC EVENT SCHEDULING
belongs to NP, and every decision problem $L$ in NP has a polynomial-time many-one reduction to it.

Source: Derived here from the repository page
[PERIODIC EVENT SCHEDULING is NP-complete](https://github.com/facebookresearch/atlas-lean/blob/4186b1c6eb1f9c2f7ff508b2ddc8a51e647ab0c9/graph/roadmap/TheoryOfComputation/np-completeness/scheduling/timetabling-and-staff-scheduling/periodic-event-scheduling-np-complete.md),
which credits [P. Serafini and W. Ukovich, *A mathematical model for periodic scheduling
problems*][serafini1989mathematical] (not read; unverified). -/
public theorem periodicEventScheduling_npComplete :
    MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete periodicEventSchedulingDec :=
  -- The proof combines membership in NP with the reduction from SAT: SAT is NP-complete by the
  -- Cook–Levin theorem, and NP-hardness transfers along polynomial-time many-one reductions.
  ⟨periodicEventScheduling_mem_NP,
    Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_periodicEventScheduling⟩

end MetaMathlibExt.Complexity.NPComplete.PeriodicEventScheduling
