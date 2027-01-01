/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.HarmoniousColoringTreesDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.HarmoniousColoringTreesHardness
import CSLibExt.Complexity.NPComplete.HarmoniousColoringTreesHarmoniousColoringTreesMemNP

/-!
# HARMONIOUS COLORING OF TREES is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.HarmoniousColoringTrees

/-- **HARMONIOUS COLORING OF TREES is NP-complete.** The decision problem on bitstrings belongs to
NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: K. Edwards and C. McDiarmid, "The complexity of harmonious colouring for trees", Discrete
Applied Mathematics 57 (1995), 133-144, doi:10.1016/0166-218X(94)00100-R. -/
public theorem harmoniousColoringTrees_npComplete :
    Cslib.Complexity.NPComplete harmoniousColoringTreesDec :=
  Cslib.Complexity.NPComplete.mk harmoniousColoringTrees_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_harmoniousColoringTrees)

end MetaMathlibExt.Complexity.NPComplete.HarmoniousColoringTrees
