/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumCoverSetSizeAtMostThreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MinimumCoverSetSizeAtMostThreeHardness
import CSLibExt.Complexity.NPComplete.MinimumCoverSetSizeAtMostThreeMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# MINIMUM COVER with sets of size at most 3 is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumCoverSetSizeAtMostThree

/-- MINIMUM COVER with sets of size at most 3 is NP-complete. -/
public theorem minimumCoverSetSizeAtMostThree_npComplete :
    Cslib.Complexity.NPComplete minimumCoverSetSizeAtMostThreeDec :=
  Cslib.Complexity.NPComplete.mk minimumCoverSetSizeAtMostThree_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_minimumCoverSetSizeAtMostThree)

end MetaMathlibExt.Complexity.NPComplete.MinimumCoverSetSizeAtMostThree
