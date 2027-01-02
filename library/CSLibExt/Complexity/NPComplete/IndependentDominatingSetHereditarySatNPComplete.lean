/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.IndependentDominatingSetHereditarySatDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.IndependentDominatingSetHereditarySatMemNP
import CSLibExt.Complexity.NPComplete.IndependentDominatingSetHereditarySat

/-!
# INDEPENDENT DOMINATING SET on hereditary sat graphs is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSetHereditarySat

/-- **INDEPENDENT DOMINATING SET on hereditary sat graphs is NP-complete.** The input specifies
a size bound `K` with `1 ≤ K ≤ n` for a graph on `n` vertices. The bitstring decision problem
belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one
reduction.

Source: I. E. Zverovich, "Satgraphs and independent domination. Part 1", Theoretical Computer
Science 352(1-3) (2006), 47-56, doi:10.1016/j.tcs.2005.08.038. ISGCI, Information System on
Graph Classes and their Inclusions, class hereditary sat (gc_1218,
https://www.graphclasses.org/classes/gc_1218.html), problem Independent dominating set. M. R.
Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT2] DOMINATING SET. -/
public theorem independentDominatingSetHereditarySat_npComplete :
    Cslib.Complexity.NPComplete independentDominatingSetHereditarySatDec :=
  Cslib.Complexity.NPComplete.mk independentDominatingSetHereditarySat_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_independentDominatingSetHereditarySat)

end MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSetHereditarySat
