/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.IntervalEdgeColorabilityBipartiteDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.IntervalEdgeColorabilityBipartiteHardness
import CSLibExt.Complexity.NPComplete.IntervalEdgeColorabilityBipartiteIntervalEdgeColorabilityBipartiteMemNP

/-!
# INTERVAL EDGE-COLORABILITY OF BIPARTITE GRAPHS is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.IntervalEdgeColorabilityBipartite

/-- **INTERVAL EDGE-COLORABILITY OF BIPARTITE GRAPHS is NP-complete.** The decision problem on
bitstrings belongs to NP, and every decision problem in NP has a polynomial-time many-one
reduction to it.

Source: S. V. Sevast'janov, "Interval colorability of the edges of a bipartite graph", Metody
Diskretnogo Analiza 50 (1990), 61-72 (in Russian). C. J. Casselgren and P. A. Petrosyan, "Improper
interval edge colorings of graphs", Discrete Applied Mathematics 305 (2021), 164-178,
doi:10.1016/j.dam.2021.08.038 (Section 1). A. S. Asratian and R. R. Kamalian, "Investigation on
interval edge-colorings of graphs", Journal of Combinatorial Theory, Series B 62 (1994), 34-43,
doi:10.1006/jctb.1994.1053 (the notion of an interval edge coloring). -/
public theorem intervalEdgeColorabilityBipartite_npComplete :
    Cslib.Complexity.NPComplete intervalEdgeColorabilityBipartiteDec :=
  Cslib.Complexity.NPComplete.mk intervalEdgeColorabilityBipartite_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_intervalEdgeColorabilityBipartite)

end MetaMathlibExt.Complexity.NPComplete.IntervalEdgeColorabilityBipartite
