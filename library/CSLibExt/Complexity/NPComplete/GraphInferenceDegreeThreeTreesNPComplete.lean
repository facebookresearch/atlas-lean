/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.GraphInferenceDegreeThreeTreesDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.GraphInferenceDegreeThreeTreesHardness
import CSLibExt.Complexity.NPComplete.GraphInferenceDegreeThreeTreesMemNP

/-!
# GRAPH INFERENCE FROM A WALK FOR TREES OF DEGREE AT MOST 3 is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.GraphInferenceDegreeThreeTrees

/-- GRAPH INFERENCE FROM A WALK is NP-complete for trees of maximum degree at most three.

Source: O. Maruyama and S. Miyano, "Graph inference from a walk for trees of bounded degree 3 is
NP-complete", in *Mathematical Foundations of Computer Science 1995*, Lecture Notes in Computer
Science 969, Springer (1995), 257-266, doi:10.1007/3-540-60246-1_132 (Theorem 1; full version:
RIFIS Technical Report 94, Kyushu University (1994), https://hdl.handle.net/2324/3076). P.
Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems*, problem MINIMUM GRAPH
INFERENCE. -/
public theorem graphInferenceDegreeThreeTrees_npComplete :
    Cslib.Complexity.NPComplete graphInferenceDegreeThreeTreesDec :=
  Cslib.Complexity.NPComplete.mk graphInferenceDegreeThreeTrees_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_graphInferenceDegreeThreeTrees)

end MetaMathlibExt.Complexity.NPComplete.GraphInferenceDegreeThreeTrees
