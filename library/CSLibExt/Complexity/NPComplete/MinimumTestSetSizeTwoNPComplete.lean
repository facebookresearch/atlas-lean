/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumTestSetSizeTwoDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MinimumTestSetSizeTwoHardness
import CSLibExt.Complexity.NPComplete.MinimumTestSetSizeTwoMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# MINIMUM TEST SET with tests of size at most 2 is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumTestSetSizeTwo

/-- MINIMUM TEST SET with tests of size at most 2 is NP-complete. -/
public theorem minimumTestSetSizeTwo_npComplete :
    Cslib.Complexity.NPComplete minimumTestSetSizeTwoDec :=
  Cslib.Complexity.NPComplete.mk minimumTestSetSizeTwo_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_minimumTestSetSizeTwo)

end MetaMathlibExt.Complexity.NPComplete.MinimumTestSetSizeTwo
