/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CoveringByCompleteBipartiteSubgraphsDefs
import CSLibExt.Complexity.NPComplete.CoveringByCompleteBipartiteSubgraphsHardness
import CSLibExt.Complexity.NPComplete.CoveringByCompleteBipartiteSubgraphsMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # COVERING BY COMPLETE BIPARTITE SUBGRAPHS is NP-complete -/

namespace MetaMathlibExt.Complexity.NPComplete.CoveringByCompleteBipartiteSubgraphs

/-- **COVERING BY COMPLETE BIPARTITE SUBGRAPHS is NP-complete.** Its decision problem over
bitstrings belongs to NP, and every decision problem in NP has a polynomial-time many-one
reduction to it.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem GT18 (not read; unverified). -/
public theorem coveringByCompleteBipartiteSubgraphsDec_npComplete :
    Cslib.Complexity.NPComplete coveringByCompleteBipartiteSubgraphsDec :=
  Cslib.Complexity.NPComplete.mk coveringByCompleteBipartiteSubgraphs_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_coveringByCompleteBipartiteSubgraphs)

end MetaMathlibExt.Complexity.NPComplete.CoveringByCompleteBipartiteSubgraphs
