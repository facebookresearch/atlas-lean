/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorOpenShopChainsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.TwoProcessorOpenShopChainsHardness
import CSLibExt.Complexity.NPComplete.TwoProcessorOpenShopChainsMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# TWO-PROCESSOR OPEN-SHOP SCHEDULING WITH CHAINS is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorOpenShopChains

/-- **TWO-PROCESSOR OPEN-SHOP SCHEDULING WITH CHAINS is NP-complete.** The decision problem over
bitstrings belongs to NP, and every decision problem in NP has a polynomial-time many-one
reduction to it.

Source: V. S. Tanaev, Y. N. Sotskov and V. A. Strusevich, *Scheduling Theory. Multi-Stage
Systems*, Mathematics and its Applications 285, Kluwer Academic Publishers, Dordrecht (1994),
doi:10.1007/978-94-011-1192-8 (not available here); recorded as strongly NP-hard (a minimal
NP-hard problem) in P. Brucker and S. Knust, *Complexity results for scheduling problems*, class
"Open-shop problems without preemption" (University of Osnabrück), problem `O2|chains|C_max`,
credited to Tanaev et al. (1994). -/
public theorem twoProcessorOpenShopChains_npComplete :
    Cslib.Complexity.NPComplete twoProcessorOpenShopChainsDec :=
  Cslib.Complexity.NPComplete.mk twoProcessorOpenShopChains_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_twoProcessorOpenShopChains)

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorOpenShopChains
