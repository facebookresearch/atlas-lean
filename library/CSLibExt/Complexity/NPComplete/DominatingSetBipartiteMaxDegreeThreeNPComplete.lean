/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DominatingSetBipartiteMaxDegreeThreeDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.DominatingSetBipartiteMaxDegreeThreeMemNP
import CSLibExt.Complexity.NPComplete.DominatingSetBipartiteMaxDegreeThreeHardness

/-!
# DOMINATING SET on bipartite graphs of maximum degree at most 3 is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetBipartiteMaxDegreeThree

/-- **DOMINATING SET on bipartite graphs of maximum degree at most 3 is NP-complete.** The input
specifies a size bound `K` with `1 ≤ K ≤ n` for a graph on `n` vertices. The bitstring decision
problem belongs to NP, and every decision problem in NP reduces to it by a polynomial-time
many-one reduction.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), p. 190, problem [GT2] DOMINATING SET. I. E. Zverovich
and V. E. Zverovich, "An induced subgraph characterization of domination perfect graphs",
Journal of Graph Theory 20 (1995), 375-395, doi:10.1002/jgt.3190200313. ISGCI, *Information
System on Graph Classes and their Inclusions*, class `gc_941` (bipartite ∩ maximum degree 3,
https://www.graphclasses.org/classes/gc_941.html), problem Domination: NP-complete, from the
subclass bipartite ∩ girth >= 9 ∩ maximum degree 3 ∩ planar (Zverovich and Zverovich 1995). -/
public theorem dominatingSetBipartiteMaxDegreeThree_npComplete :
    Cslib.Complexity.NPComplete dominatingSetBipartiteMaxDegreeThreeDec :=
  Cslib.Complexity.NPComplete.mk dominatingSetBipartiteMaxDegreeThree_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_dominatingSetBipartiteMaxDegreeThree)

end MetaMathlibExt.Complexity.NPComplete.DominatingSetBipartiteMaxDegreeThree
