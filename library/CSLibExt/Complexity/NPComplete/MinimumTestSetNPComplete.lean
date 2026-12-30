/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumTestSetDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MinimumTestSetHardness
import CSLibExt.Complexity.NPComplete.MinimumTestSetMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# MINIMUM TEST SET is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumTestSet

/-- MINIMUM TEST SET is NP-complete. -/
public theorem minimumTestSet_npComplete : Cslib.Complexity.NPComplete minimumTestSetDec :=
  Cslib.Complexity.NPComplete.mk minimumTestSet_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_minimumTestSet)

end MetaMathlibExt.Complexity.NPComplete.MinimumTestSet
