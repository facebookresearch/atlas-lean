/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TwoProcessorNoWaitFlowShopMeanFlowTimeHardness
import CSLibExt.Complexity.NPComplete.TwoProcessorNoWaitFlowShopMeanFlowTimeMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

namespace CSLibExtTest.Complexity.NPComplete.TwoProcessorNoWaitFlowShopMeanFlowTimeHardness

open Cslib.Complexity
open MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitFlowShopMeanFlowTime

-- Hardness transfers from binary SAT, and with membership in NP it gives NP-completeness.
example : NPComplete twoProcessorNoWaitFlowShopMeanFlowTimeDec :=
  NPComplete.mk twoProcessorNoWaitFlowShopMeanFlowTime_mem_NP
    (NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_twoProcessorNoWaitFlowShopMeanFlowTime)

end CSLibExtTest.Complexity.NPComplete.TwoProcessorNoWaitFlowShopMeanFlowTimeHardness
