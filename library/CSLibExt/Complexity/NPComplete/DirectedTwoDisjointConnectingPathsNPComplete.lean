/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DirectedTwoDisjointConnectingPathsDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.DirectedTwoDisjointConnectingPathsHardness
import CSLibExt.Complexity.NPComplete.DirectedTwoDisjointConnectingPathsMemNP

/-!
# DIRECTED TWO DISJOINT CONNECTING PATHS is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.DirectedTwoDisjointConnectingPaths

/-- **DIRECTED TWO DISJOINT CONNECTING PATHS is NP-complete.**

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [ND40] DISJOINT CONNECTING PATHS, p. 217. S.
Fortune, J. Hopcroft, and J. Wyllie, "The directed subgraph homeomorphism problem", Theoretical
Computer Science 10 (1980), 111-121, doi:10.1016/0304-3975(80)90009-2. -/
public theorem directedTwoDisjointConnectingPaths_npComplete :
    Cslib.Complexity.NPComplete directedTwoDisjointConnectingPathsDec :=
  Cslib.Complexity.NPComplete.mk directedTwoDisjointConnectingPaths_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_directedTwoDisjointConnectingPaths)

end MetaMathlibExt.Complexity.NPComplete.DirectedTwoDisjointConnectingPaths
