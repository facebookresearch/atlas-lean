/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BicliqueEdgeCoverDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.BicliqueEdgeCoverHardness
import CSLibExt.Complexity.NPComplete.BicliqueEdgeCoverMemNP

/-!
# BICLIQUE EDGE COVER is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.BicliqueEdgeCover

/-- **BICLIQUE EDGE COVER is NP-complete.** The decision problem on bitstrings belongs to NP,
and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: Michael R. Garey and David S. Johnson, *Computers and Intractability* (1979), BICLIQUE
COVER. -/
public theorem bicliqueEdgeCover_npComplete :
    Cslib.Complexity.NPComplete bicliqueEdgeCoverDec :=
  Cslib.Complexity.NPComplete.mk bicliqueEdgeCover_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_bicliqueEdgeCover)

end MetaMathlibExt.Complexity.NPComplete.BicliqueEdgeCover
