/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeColorabilityDiameterThreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.ThreeColorabilityDiameterThreeHardness
import CSLibExt.Complexity.NPComplete.ThreeColorabilityDiameterThreeMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# 3-COLORABILITY OF GRAPHS OF DIAMETER AT MOST 3 is NP-complete

## Sources

- G. B. Mertzios and P. G. Spirakis, "Algorithms and almost tight results for 3-colorability of
  small diameter graphs", Algorithmica 74(1) (2016), 385-414, doi:10.1007/s00453-014-9949-6
  (Theorem 6: 3-coloring is NP-complete on triangle-free graphs with diameter 3 and radius 2).
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityDiameterThree

/-- **3-COLORABILITY OF GRAPHS OF DIAMETER AT MOST 3 is NP-complete.** The graph has at least
one vertex. The decision problem belongs to NP, and every decision problem in NP has a
polynomial-time many-one reduction to it. -/
public theorem threeColorabilityDiameterThree_npComplete :
    Cslib.Complexity.NPComplete threeColorabilityDiameterThreeDec :=
  Cslib.Complexity.NPComplete.mk threeColorabilityDiameterThree_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_threeColorabilityDiameterThree)

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityDiameterThree
