/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TotalCompletionTimeWithReleaseTimesDefs
import CSLibExt.Complexity.NPComplete.TotalCompletionTimeWithReleaseTimesHardness
import CSLibExt.Complexity.NPComplete.TotalCompletionTimeWithReleaseTimesMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# Total completion time with release times is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.TotalCompletionTimeWithReleaseTimes

/-- The decision problem of bounding the sum of completion times on one machine with individual
release times belongs to NP. Every decision problem in NP reduces to it by a polynomial-time
many-one reduction.

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [SS4] SEQUENCING TO MINIMIZE WEIGHTED COMPLETION
TIME (comment: with individual task release times instead of the partial order, NP-complete in
the strong sense even if all task weights are 1).
J. K. Lenstra, A. H. G. Rinnooy Kan, and P. Brucker, "Complexity of machine scheduling
problems", Annals of Discrete Mathematics 1 (1977), 343-362, doi:10.1016/S0167-5060(08)70743-X,
Theorem 4(a) (KNAPSACK reduces to `1|rⱼ|∑ Cⱼ`). -/
public theorem totalCompletionTimeWithReleaseTimes_npComplete :
    Cslib.Complexity.NPComplete totalCompletionTimeWithReleaseTimesDec :=
  Cslib.Complexity.NPComplete.mk totalCompletionTimeWithReleaseTimes_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_totalCompletionTimeWithReleaseTimes)

end MetaMathlibExt.Complexity.NPComplete.TotalCompletionTimeWithReleaseTimes
