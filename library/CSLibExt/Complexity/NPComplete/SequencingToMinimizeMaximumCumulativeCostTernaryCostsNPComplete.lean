/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SequencingToMinimizeMaximumCumulativeCostTernaryCostsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.SequencingToMinimizeMaximumCumulativeCostTernaryCostsMemNP
import CSLibExt.Complexity.NPComplete.SequencingToMinimizeMaximumCumulativeCostTernaryCostsSatDecPolyManyOneRedSequencingToMinimizeMaximumCumulativeCostTernaryCosts
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# SEQUENCING TO MINIMIZE MAXIMUM CUMULATIVE COST WITH COSTS IN −1, 0 AND 1 is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.SequencingToMinimizeMaximumCumulativeCostTernaryCosts

/-- **SEQUENCING TO MINIMIZE MAXIMUM CUMULATIVE COST WITH COSTS IN −1, 0 AND 1 is NP-complete.** The
decision problem belongs to NP, and every decision problem in NP reduces to it by a polynomial-time
many-one reduction. -/
public theorem sequencingToMinimizeMaximumCumulativeCostTernaryCosts_npComplete :
    Cslib.Complexity.NPComplete sequencingToMinimizeMaximumCumulativeCostTernaryCostsDec :=
  Cslib.Complexity.NPComplete.mk sequencingToMinimizeMaximumCumulativeCostTernaryCosts_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_sequencingToMinimizeMaximumCumulativeCostTernaryCosts)

end MetaMathlibExt.Complexity.NPComplete.SequencingToMinimizeMaximumCumulativeCostTernaryCosts
