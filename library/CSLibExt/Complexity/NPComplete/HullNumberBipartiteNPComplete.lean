/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.HullNumberBipartiteDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.HullNumberBipartiteMemNP
import CSLibExt.Complexity.NPComplete.HullNumberBipartiteHardness

/-!
# HULL NUMBER is NP-complete on bipartite graphs
-/

namespace MetaMathlibExt.Complexity.NPComplete.HullNumberBipartite

/-- **HULL NUMBER is NP-complete on bipartite graphs.** The input gives a bipartite graph and a
positive bound on its geodetic hull number. The bitstring decision problem belongs to NP, and
every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Source: J. Araujo, V. Campos, F. Giroire, L. Sampaio and R. Soares, "On the hull number of some
graph classes", Electronic Notes in Discrete Mathematics 38 (2011), 49-55,
doi:10.1016/j.endm.2011.09.009. M. C. Dourado, J. G. Gimbel, J. Kratochvíl, F. Protti and J. L.
Szwarcfiter, "On the computation of the hull number of a graph", Discrete Mathematics 309
(2009), 5668-5674, doi:10.1016/j.disc.2008.04.020 (general graphs). -/
public theorem hullNumberBipartite_npComplete :
    Cslib.Complexity.NPComplete hullNumberBipartiteDec :=
  Cslib.Complexity.NPComplete.mk hullNumberBipartite_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_hullNumberBipartite)

end MetaMathlibExt.Complexity.NPComplete.HullNumberBipartite
