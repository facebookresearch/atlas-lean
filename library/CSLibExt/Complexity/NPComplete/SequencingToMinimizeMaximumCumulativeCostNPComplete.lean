/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SequencingToMinimizeMaximumCumulativeCostDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.SequencingToMinimizeMaximumCumulativeCostHardness
import CSLibExt.Complexity.NPComplete.SequencingToMinimizeMaximumCumulativeCostMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# SEQUENCING TO MINIMIZE MAXIMUM CUMULATIVE COST is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.SequencingToMinimizeMaximumCumulativeCost

/-- **SEQUENCING TO MINIMIZE MAXIMUM CUMULATIVE COST is NP-complete.** The decision problem belongs
to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction. -/
public theorem sequencingToMinimizeMaximumCumulativeCost_npComplete :
    Cslib.Complexity.NPComplete sequencingToMinimizeMaximumCumulativeCostDec :=
  Cslib.Complexity.NPComplete.mk sequencingToMinimizeMaximumCumulativeCost_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_sequencingToMinimizeMaximumCumulativeCost)

end MetaMathlibExt.Complexity.NPComplete.SequencingToMinimizeMaximumCumulativeCost
