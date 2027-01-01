/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumTestSetUnionsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MinimumTestSetUnionsMemNP
import CSLibExt.Complexity.NPComplete.MinimumTestSetUnionsSatDecPolyManyOneRedMinimumTestSetUnions
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# MINIMUM TEST SET with unions of tests is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumTestSetUnions

/-- MINIMUM TEST SET with unions of tests is NP-complete. -/
public theorem minimumTestSetUnions_npComplete :
    Cslib.Complexity.NPComplete minimumTestSetUnionsDec :=
  Cslib.Complexity.NPComplete.mk minimumTestSetUnions_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_minimumTestSetUnions)

end MetaMathlibExt.Complexity.NPComplete.MinimumTestSetUnions
