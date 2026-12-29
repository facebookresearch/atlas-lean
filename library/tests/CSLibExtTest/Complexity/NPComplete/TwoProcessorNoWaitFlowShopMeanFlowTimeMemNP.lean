/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoProcessorNoWaitFlowShopMeanFlowTimeMemNP

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitFlowShopMeanFlowTime

open MetaMathlibExt.BitstringEncoding (bitEncode)

example : twoProcessorNoWaitFlowShopMeanFlowTimeDec ∈ Cslib.Complexity.NP :=
  twoProcessorNoWaitFlowShopMeanFlowTime_mem_NP

-- Two jobs of two tasks on two processors, with flow-time bound `5`, pass the processor check.
example : twoTest (bitEncode
    ((2, [[1, 1], [1, 1]], 5) : NoWaitFlowShopScheduling.NoWaitFlowShopSchedulingInstance)) =
      true := by
  decide +kernel

-- The same jobs, extended to three tasks on three processors, are rejected.
example : twoTest (bitEncode
    ((3, [[1, 1, 1], [1, 1, 1]], 5) : NoWaitFlowShopScheduling.NoWaitFlowShopSchedulingInstance)) =
      false := by
  decide +kernel

-- A single processor is rejected.
example : twoTest (bitEncode
    ((1, [[1], [1]], 5) : NoWaitFlowShopScheduling.NoWaitFlowShopSchedulingInstance)) =
      false := by
  decide +kernel

-- A bit string that encodes no instance is rejected.
example : twoTest [true] = false := by
  decide +kernel

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitFlowShopMeanFlowTime
