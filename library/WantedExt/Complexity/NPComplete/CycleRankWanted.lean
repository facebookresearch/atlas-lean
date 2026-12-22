/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# CYCLE RANK is NP-complete

Source:
H. Gruber, "Digraph complexity measures and applications in formal language theory",
Discrete Mathematics and Theoretical Computer Science 14(2) (2012), 189-204,
doi:10.46298/dmtcs.583, Definition 1 and Theorem 10;
L. C. Eggan, "Transition graphs and the star-height of regular events", Michigan Mathematical
Journal 10(4) (1963), 385-397, doi:10.1307/mmj/1028998975 (definition of cycle rank).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CycleRankMemNP

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CycleRank

/-- **SAT reduces to CYCLE RANK.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: Gruber (2012), Theorem 10. -/
public theorem_wanted satDec_polyManyOneRed_cycleRank :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec cycleRankDec

end MetaMathlibExt.Complexity.NPComplete.CycleRank
