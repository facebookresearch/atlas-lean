/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.Mahaney
public import CSLibExt.Complexity.NPComplete.BalancedBicliqueDefs
import CSLibExt.Complexity.NPComplete.BalancedBicliqueMemNP
import CSLibExt.Complexity.NPComplete.BalancedBicliqueSatDecPolyManyOneRedBalancedBiclique
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# BALANCED BICLIQUE is NP-complete

This module proves `balancedBiclique_npComplete`: BALANCED BICLIQUE is NP-complete.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BalancedBiclique

/-- **BALANCED BICLIQUE is NP-complete.** The decision problem BALANCED BICLIQUE belongs to NP,
and every decision problem $L$ in NP has a polynomial-time many-one reduction to it.

Source: derived here from the repository page `balanced-biclique-np-complete.md` in
`graph/roadmap/TheoryOfComputation/np-completeness/graph-covering-and-domination/`
(subfolder `cliques-independent-sets-and-bicliques/balanced-biclique/`), which credits
[Michael R. Garey and David S. Johnson, *Computers and Intractability*
(BALANCED COMPLETE BIPARTITE SUBGRAPH)][garey1979computers] (not read; unverified) and David S.
Johnson, "The NP-completeness column: an ongoing guide", Journal of Algorithms 8 (1987)
(not read; unverified). -/
public theorem balancedBiclique_npComplete :
    MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete balancedBicliqueDec :=
  ⟨balancedBiclique_mem_NP,
    Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_balancedBiclique⟩

end MetaMathlibExt.Complexity.NPComplete.BalancedBiclique
