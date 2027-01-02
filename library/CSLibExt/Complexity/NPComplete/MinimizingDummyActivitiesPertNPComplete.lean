/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimizingDummyActivitiesPertDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MinimizingDummyActivitiesPertMemNP
import CSLibExt.Complexity.NPComplete.MinimizingDummyActivitiesPertSatDecPolyManyOneRedMinimizingDummyActivities
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# MINIMIZING DUMMY ACTIVITIES IN PERT NETWORKS is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimizingDummyActivitiesPert

/-- **MINIMIZING DUMMY ACTIVITIES IN PERT NETWORKS is NP-complete.** The decision problem belongs to
NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction. -/
public theorem minimizingDummyActivities_npComplete :
    Cslib.Complexity.NPComplete minimizingDummyActivitiesDec :=
  Cslib.Complexity.NPComplete.mk minimizingDummyActivities_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_minimizingDummyActivities)

end MetaMathlibExt.Complexity.NPComplete.MinimizingDummyActivitiesPert
