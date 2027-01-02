/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumSpanningTreeDeletingKEdgesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MinimumSpanningTreeDeletingKEdgesHardness
import CSLibExt.Complexity.NPComplete.MinimumSpanningTreeDeletingKEdgesMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# MINIMUM SPANNING TREE DELETING K EDGES is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumSpanningTreeDeletingKEdges

/-- **MINIMUM SPANNING TREE DELETING K EDGES is NP-complete.** The decision problem MINIMUM
SPANNING TREE DELETING K EDGES belongs to NP, and every decision problem in NP has a
polynomial-time many-one reduction to it.

Source: Frederickson and Solis-Oba (1999); Liang (2001); Crescenzi and Kann, MAXIMUM MINIMUM
SPANNING TREE DELETING K EDGES. -/
public theorem minimumSpanningTreeDeletingKEdges_npComplete :
    Cslib.Complexity.NPComplete minimumSpanningTreeDeletingKEdgesDec :=
  Cslib.Complexity.NPComplete.mk minimumSpanningTreeDeletingKEdges_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_minimumSpanningTreeDeletingKEdges)

end MetaMathlibExt.Complexity.NPComplete.MinimumSpanningTreeDeletingKEdges
