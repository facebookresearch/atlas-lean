/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SimpleMaxCutCoBipartiteDefs
import CSLibExt.Complexity.NPComplete.SimpleMaxCutCoBipartiteHardness
import CSLibExt.Complexity.NPComplete.SimpleMaxCutCoBipartiteMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# MAXIMUM CUT ON CO-BIPARTITE GRAPHS is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutCoBipartite

/-- **MAXIMUM CUT ON CO-BIPARTITE GRAPHS is NP-complete.** The following problem belongs to NP, and
every decision problem in NP reduces to it by a polynomial-time many-one reduction: given the
complement of a bipartite graph and a positive integer `K`, can the vertices be split into two sets
with at least `K` edges between them?

Source: H. L. Bodlaender and K. Jansen, "On the complexity of the maximum cut problem", Nordic
Journal of Computing 7 (2000), 14-31 (STACS 1994, LNCS 775, 769-780, doi:10.1007/3-540-57785-8_189).
R. Adhikary, K. Bose, S. Mukherjee and B. Roy, "Complexity of maximum cut on interval graphs",
Discrete & Computational Geometry 70 (2023), 307-322, doi:10.1007/s00454-022-00472-y. ISGCI, class
"co-bipartite" (gc_486), problem Maximum cut, NP-complete. -/
public theorem simpleMaxCutCoBipartite_npComplete :
    Cslib.Complexity.NPComplete simpleMaxCutCoBipartiteDec :=
  Cslib.Complexity.NPComplete.mk simpleMaxCutCoBipartite_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_simpleMaxCutCoBipartite)

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutCoBipartite
