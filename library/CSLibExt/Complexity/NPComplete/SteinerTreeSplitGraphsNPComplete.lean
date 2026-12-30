/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SteinerTreeSplitGraphsMemNP
import CSLibExt.Complexity.NPComplete.SteinerTreeSplitGraphsHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# STEINER TREE IN SPLIT GRAPHS is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.SteinerTreeSplitGraphs

/-- **STEINER TREE IN SPLIT GRAPHS is NP-complete.** The decision problem, with the terminals and
the bound `K` on the number of edges of the tree included in the input, belongs to NP, and every
decision problem in NP reduces to it by a polynomial-time many-one reduction. -/
public theorem steinerTreeSplitGraphs_npComplete :
    Cslib.Complexity.NPComplete steinerTreeSplitGraphsDec :=
  Cslib.Complexity.NPComplete.mk steinerTreeSplitGraphs_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_steinerTreeSplitGraphs)

end MetaMathlibExt.Complexity.NPComplete.SteinerTreeSplitGraphs
