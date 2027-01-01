/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.EfficientDominationDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.EfficientDominationMemNP
import CSLibExt.Complexity.NPComplete.EfficientDominationHardness

/-!
# EFFICIENT DOMINATION (PERFECT CODE) is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.EfficientDomination

/-- **EFFICIENT DOMINATION (PERFECT CODE) is NP-complete.** Each vertex must lie in the closed
neighbourhood of exactly one chosen vertex. The bitstring decision problem belongs to NP, and
every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Source: Michael R. Garey and David S. Johnson, *Computers and Intractability* (1979), EFFICIENT
DOMINATION; Derek G. Corneil and Yehoshua Perl, "Clustering and domination in perfect graphs"
(1984) and the perfect-code literature. -/
public theorem efficientDomination_npComplete :
    Cslib.Complexity.NPComplete efficientDominationDec :=
  Cslib.Complexity.NPComplete.mk efficientDomination_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_efficientDomination)

end MetaMathlibExt.Complexity.NPComplete.EfficientDomination
