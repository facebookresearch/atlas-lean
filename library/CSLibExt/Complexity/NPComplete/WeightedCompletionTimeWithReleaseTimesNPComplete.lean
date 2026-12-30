/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.WeightedCompletionTimeWithReleaseTimesDefs
import CSLibExt.Complexity.NPComplete.WeightedCompletionTimeWithReleaseTimesMemNP
import CSLibExt.Complexity.NPComplete.WeightedCompletionTimeWithReleaseTimesSatDecPolyManyOneRedWeightedCompletionTimeWithReleaseTimes
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# Weighted completion time with release times is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.WeightedCompletionTimeWithReleaseTimes

/-- The decision problem of bounding the weighted sum of completion times on one machine with
individual release times belongs to NP. Every decision problem in NP reduces to it by a
polynomial-time many-one reduction.

Source:
P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems*, web edition (2000),
problem MINIMUM SEQUENCING WITH RELEASE TIMES.
J. K. Lenstra, A. H. G. Rinnooy Kan, and P. Brucker, "Complexity of machine scheduling
problems", Annals of Discrete Mathematics 1 (1977), 343-362, doi:10.1016/S0167-5060(08)70743-X,
Theorem 4(a) (`1|rⱼ|∑ Cⱼ` is NP-hard). -/
public theorem weightedCompletionTimeWithReleaseTimes_npComplete :
    Cslib.Complexity.NPComplete weightedCompletionTimeWithReleaseTimesDec :=
  Cslib.Complexity.NPComplete.mk weightedCompletionTimeWithReleaseTimes_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_weightedCompletionTimeWithReleaseTimes)

end MetaMathlibExt.Complexity.NPComplete.WeightedCompletionTimeWithReleaseTimes
