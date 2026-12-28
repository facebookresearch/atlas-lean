/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TwoProcessorUnitNoWaitJobShopChainsCompletionTimeTwoProcessorUnitNoWaitJobShopChainsCompletionTimeMemNP

/-! The exported theorem proves membership in the canonical complexity class. -/

open MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitNoWaitJobShopChainsCompletionTime

example : twoProcessorUnitNoWaitJobShopChainsCompletionTimeDec ∈ Cslib.Complexity.NP :=
  twoProcessorUnitNoWaitJobShopChainsCompletionTime_mem_NP
