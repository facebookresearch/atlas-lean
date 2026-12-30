/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.KSpanningTreeDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.KSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.KSpanningTreeSatDecPolyManyOneRedKSpanningTree

/-!
# K-SPANNING TREE is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.KSpanningTree

/-- **K-SPANNING TREE is NP-complete:** the decision problem on bitstrings belongs to NP, and
every decision problem in NP has a polynomial-time many-one reduction to it. -/
public theorem kSpanningTree_npComplete :
    Cslib.Complexity.NPComplete kSpanningTreeDec :=
  Cslib.Complexity.NPComplete.mk kSpanningTree_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_kSpanningTree)

end MetaMathlibExt.Complexity.NPComplete.KSpanningTree
