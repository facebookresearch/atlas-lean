/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CaterpillarArboricityTwoDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.CaterpillarArboricityTwo.Hardness
import CSLibExt.Complexity.NPComplete.CaterpillarArboricityTwo.Membership

/-!
# CATERPILLAR ARBORICITY AT MOST 2 is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.CaterpillarArboricityTwo

/-- **CATERPILLAR ARBORICITY AT MOST 2 is NP-complete.** The edges of a simple graph must split
into two caterpillar forests. The decision problem on bitstrings belongs to NP, and every
decision problem in NP has a polynomial-time many-one reduction to it.

Source: T. C. Shermer, "On rectangle visibility graphs III. External visibility and complexity",
Proceedings of the 8th Canadian Conference on Computational Geometry (CCCG '96), Ottawa (1996),
234-239 (Section 1: definitions of caterpillars, caterpillar forests and caterpillar arboricity;
Theorem 3.2). ISGCI (Information System on Graph Classes and their Inclusions), class
"caterpillar arboricity <= 2" (gc_732), problem Recognition, NP-complete, citing Shermer. -/
public theorem caterpillarArboricityTwo_npComplete :
    Cslib.Complexity.NPComplete caterpillarArboricityTwoDec :=
  Cslib.Complexity.NPComplete.mk caterpillarArboricityTwo_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_caterpillarArboricityTwo)

end MetaMathlibExt.Complexity.NPComplete.CaterpillarArboricityTwo
