/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PeriodicEventSchedulingNPComplete
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # PERIODIC EVENT SCHEDULING is NP-complete: tests -/

namespace CSLibExtTest.Complexity.NPComplete.PeriodicEventSchedulingNPComplete

open MetaMathlibExt.Complexity.NPComplete.PeriodicEventScheduling

-- The statement, with its exact type.
example : MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete periodicEventSchedulingDec :=
  periodicEventScheduling_npComplete

-- The same statement in the form of the repository's other notion of NP-completeness.
example : Cslib.Complexity.NPComplete periodicEventSchedulingDec :=
  periodicEventScheduling_npComplete

-- NP-hardness: every decision problem in NP reduces to PERIODIC EVENT SCHEDULING.
example : Cslib.Complexity.NPHard periodicEventSchedulingDec :=
  periodicEventScheduling_npComplete.2

-- SAT, which belongs to NP, reduces to it.
example : Cslib.CookLevin.PolyManyOneRed Cslib.CookLevin.satDec periodicEventSchedulingDec :=
  periodicEventScheduling_npComplete.2 _
    Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.1

end CSLibExtTest.Complexity.NPComplete.PeriodicEventSchedulingNPComplete
