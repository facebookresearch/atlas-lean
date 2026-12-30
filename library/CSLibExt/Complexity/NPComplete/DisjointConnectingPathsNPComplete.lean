/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DisjointConnectingPathsDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.DisjointConnectingPathsSatDecPolyManyOneRedDisjointConnectingPaths
import CSLibExt.Complexity.NPComplete.DisjointConnectingPathsMemNP

/-!
# DISJOINT CONNECTING PATHS is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.DisjointConnectingPaths

/-- **DISJOINT CONNECTING PATHS is NP-complete.**

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [ND40] DISJOINT CONNECTING PATHS. R. M. Karp, "On
the computational complexity of combinatorial problems", Networks 5 (1975), 45-68,
doi:10.1002/net.1975.5.1.45. J. F. Lynch, "The equivalence of theorem proving and the
interconnection problem", ACM SIGDA Newsletter 5 (1975), 31-36, doi:10.1145/1061425.1061430. -/
public theorem disjointConnectingPaths_npComplete :
    Cslib.Complexity.NPComplete disjointConnectingPathsDec :=
  Cslib.Complexity.NPComplete.mk disjointConnectingPaths_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_disjointConnectingPaths)

end MetaMathlibExt.Complexity.NPComplete.DisjointConnectingPaths
