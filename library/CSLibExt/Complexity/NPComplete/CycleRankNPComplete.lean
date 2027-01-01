/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CycleRankDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.CycleRankHardness
import CSLibExt.Complexity.NPComplete.CycleRankMemNP

/-!
# CYCLE RANK is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.CycleRank

/-- **CYCLE RANK is NP-complete.** The decision problem on bitstrings belongs to NP, and every
decision problem in NP has a polynomial-time many-one reduction to it.

Source: H. Gruber, "Digraph complexity measures and applications in formal language theory",
Discrete Mathematics and Theoretical Computer Science 14(2) (2012), 189-204,
doi:10.46298/dmtcs.583, Definition 1 and Theorem 10. L. C. Eggan, "Transition graphs and the
star-height of regular events", Michigan Mathematical Journal 10(4) (1963), 385-397,
doi:10.1307/mmj/1028998975 (definition of cycle rank). -/
public theorem cycleRank_npComplete :
    Cslib.Complexity.NPComplete cycleRankDec :=
  Cslib.Complexity.NPComplete.mk cycleRank_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_cycleRank)

end MetaMathlibExt.Complexity.NPComplete.CycleRank
