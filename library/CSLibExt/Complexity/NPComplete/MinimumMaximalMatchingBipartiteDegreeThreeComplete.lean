/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumMaximalMatchingBipartiteDegreeThreeDefs
import CSLibExt.Complexity.NPComplete.MinimumMaximalMatchingBipartiteDegreeThreeHardness
import CSLibExt.Complexity.NPComplete.MinimumMaximalMatchingBipartiteDegreeThreeMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # MINIMUM MAXIMAL MATCHING on bipartite graphs of maximum degree at most 3 is NP-complete -/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumMaximalMatchingBipartiteDegreeThree

/-- **MINIMUM MAXIMAL MATCHING on bipartite graphs of maximum degree at most 3 is NP-complete.**
The decision problem over bitstrings belongs to NP, and every decision problem in NP has a
polynomial-time many-one reduction to it.

Source: Garey and Johnson (1979), [GT10]; Yannakakis and Gavril (1980). -/
public theorem minimumMaximalMatchingBipartiteDegreeThree_npComplete :
    Cslib.Complexity.NPComplete minimumMaximalMatchingBipartiteDegreeThreeDec :=
  Cslib.Complexity.NPComplete.mk minimumMaximalMatchingBipartiteDegreeThree_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_minimumMaximalMatchingBipartiteDegreeThree)

end MetaMathlibExt.Complexity.NPComplete.MinimumMaximalMatchingBipartiteDegreeThree
