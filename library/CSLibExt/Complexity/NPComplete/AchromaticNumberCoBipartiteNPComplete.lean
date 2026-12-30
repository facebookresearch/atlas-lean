/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.AchromaticNumberCoBipartiteDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.AchromaticNumberCoBipartiteHardness
import CSLibExt.Complexity.NPComplete.AchromaticNumberCoBipartiteMemNP

/-!
# ACHROMATIC NUMBER on complements of bipartite graphs is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.AchromaticNumberCoBipartite

/-- **ACHROMATIC NUMBER on complements of bipartite graphs is NP-complete.** For an `n`-vertex
graph with bipartite complement and a threshold `1 ≤ K ≤ n`, the question is whether there is a
complete proper coloring with at least `K` colors. The decision problem on bitstrings belongs to
NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: Michael R. Garey and David S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT5] ACHROMATIC NUMBER. M. Yannakakis
and F. Gavril, "Edge dominating sets in graphs", *SIAM Journal on Applied Mathematics* 38
(1980), 364-372, doi:10.1137/0138030. -/
public theorem achromaticNumberCoBipartite_npComplete :
    Cslib.Complexity.NPComplete achromaticNumberCoBipartiteDec :=
  Cslib.Complexity.NPComplete.mk achromaticNumberCoBipartite_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_achromaticNumberCoBipartite)

end MetaMathlibExt.Complexity.NPComplete.AchromaticNumberCoBipartite
