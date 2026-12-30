/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumEdgeBicliqueDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MaximumEdgeBicliqueHardness
import CSLibExt.Complexity.NPComplete.MaximumEdgeBicliqueMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # MAXIMUM EDGE BICLIQUE is NP-complete -/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumEdgeBiclique

/-- **MAXIMUM EDGE BICLIQUE is NP-complete.** The decision problem over bitstrings belongs to NP,
and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: Peeters (2003). -/
public theorem maximumEdgeBiclique_npComplete :
    Cslib.Complexity.NPComplete maximumEdgeBicliqueDec :=
  Cslib.Complexity.NPComplete.mk maximumEdgeBiclique_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_maximumEdgeBiclique)

end MetaMathlibExt.Complexity.NPComplete.MaximumEdgeBiclique
