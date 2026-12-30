/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.IndependentDominatingSetBipartiteDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.IndependentDominatingSetBipartiteMemNP
import CSLibExt.Complexity.NPComplete.IndependentDominatingSetBipartiteHardness

/-!
# INDEPENDENT DOMINATING SET on bipartite graphs is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSetBipartite

/-- **INDEPENDENT DOMINATING SET on bipartite graphs is NP-complete.** The size bound `K` in the
input is positive. The bitstring decision problem belongs to NP, and every decision problem in
NP reduces to it by a polynomial-time many-one reduction.

Source: D. G. Corneil and Y. Perl, "Clustering and domination in perfect graphs", Discrete
Applied Mathematics 9(1) (1984), 27-39, doi:10.1016/0166-218X(84)90088-X. ISGCI, Information
System on Graph Classes and their Inclusions, class bipartite (gc_69,
https://www.graphclasses.org/classes/gc_69.html), problem Independent dominating set. M. R.
Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT2] DOMINATING SET. -/
public theorem independentDominatingSetBipartite_npComplete :
    Cslib.Complexity.NPComplete independentDominatingSetBipartiteDec :=
  Cslib.Complexity.NPComplete.mk independentDominatingSetBipartite_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_independentDominatingSetBipartite)

end MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSetBipartite
