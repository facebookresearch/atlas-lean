/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SpanningTreeFewBranchVerticesDefs
import CSLibExt.Complexity.NPComplete.SpanningTreeFewBranchVerticesHardness
import CSLibExt.Complexity.NPComplete.SpanningTreeFewBranchVerticesMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# SPANNING TREE WITH AT MOST K BRANCH VERTICES is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.SpanningTreeFewBranchVertices

/-- **SPANNING TREE WITH AT MOST K BRANCH VERTICES is NP-complete.** The decision problem, with the
bound `K` on the number of branch vertices included in the input, belongs to NP, and every decision
problem in NP reduces to it by a polynomial-time many-one reduction. -/
public theorem spanningTreeFewBranchVertices_npComplete :
    Cslib.Complexity.NPComplete spanningTreeFewBranchVerticesDec :=
  Cslib.Complexity.NPComplete.mk spanningTreeFewBranchVertices_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_spanningTreeFewBranchVertices)

end MetaMathlibExt.Complexity.NPComplete.SpanningTreeFewBranchVertices
