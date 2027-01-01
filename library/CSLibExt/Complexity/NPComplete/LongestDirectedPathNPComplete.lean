/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.Mahaney
public import CSLibExt.Complexity.NPComplete.LongestDirectedPathDefs
import CSLibExt.Complexity.NPComplete.LongestDirectedPathMemNP
import CSLibExt.Complexity.NPComplete.LongestDirectedPathSatDecPolyManyOneRedLongestDirectedPath
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# LONGEST DIRECTED PATH is NP-complete

This module proves `longestDirectedPath_npComplete`: LONGEST DIRECTED PATH is NP-complete.
-/

namespace MetaMathlibExt.Complexity.NPComplete.LongestDirectedPath

/-- **LONGEST DIRECTED PATH is NP-complete.** The decision problem LONGEST DIRECTED PATH belongs to
NP, and every decision problem $L$ in NP has a polynomial-time many-one reduction to it.

It follows from
`MetaMathlibExt.Complexity.NPComplete.LongestDirectedPath.longestDirectedPath_mem_NP` and
`MetaMathlibExt.Complexity.NPComplete.LongestDirectedPath.satDec_polyManyOneRed_longestDirectedPath`
by `Cslib.Complexity.NPHard.of_polyManyOneRed`, which carries the NP-hardness of SAT from
`Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete` along the reduction.

Source: derived here from the repository page `longest-directed-path-np-complete.md` in
`graph/roadmap/TheoryOfComputation/np-completeness/paths-cycles-and-subgraphs/`
(subfolder `hamiltonian-longest-induced-and-disjoint-paths/longest-path/`), which credits
[M. R. Garey and D. S. Johnson, *Computers and Intractability*
([ND29], comment)][garey1979computers] (not read; unverified) and Karp (1972), DIRECTED
HAMILTONIAN CIRCUIT (not read; unverified). -/
public theorem longestDirectedPath_npComplete :
    MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete longestDirectedPathDec :=
  ⟨longestDirectedPath_mem_NP,
    Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_longestDirectedPath⟩

end MetaMathlibExt.Complexity.NPComplete.LongestDirectedPath
