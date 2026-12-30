/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorOpenShopMeanFlowTimeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.TwoProcessorOpenShopMeanFlowTimeSatDecPolyManyOneRedTwoProcessorOpenShopMeanFlowTime
import CSLibExt.Complexity.NPComplete.TwoProcessorOpenShopMeanFlowTimeMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# TWO-PROCESSOR OPEN-SHOP MEAN FLOW TIME is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorOpenShopMeanFlowTime

/-- **TWO-PROCESSOR OPEN-SHOP MEAN FLOW TIME is NP-complete.** The decision problem on
bitstrings belongs to NP, and every decision problem in NP reduces to it by a polynomial-time
many-one reduction.

Source: J. O. Achugbue and F. Y. Chin, "Scheduling the open shop to minimize mean flow time",
SIAM Journal on Computing 11 (1982), 709-720, doi:10.1137/0211058.

Source: P. Brucker and S. Knust, *Complexity results for scheduling problems*, online
classification, class `o_nop` (open-shop problems without preemption), Universität Osnabrück
(last update 2006). -/
public theorem twoProcessorOpenShopMeanFlowTime_npComplete :
    Cslib.Complexity.NPComplete twoProcessorOpenShopMeanFlowTimeDec :=
  Cslib.Complexity.NPComplete.mk twoProcessorOpenShopMeanFlowTime_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_twoProcessorOpenShopMeanFlowTime)

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorOpenShopMeanFlowTime
