/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoProcessorFlowShopMeanFlowTimeMemNP

/-!
# TWO-PROCESSOR FLOW-SHOP MEAN FLOW TIME: NP membership tests

The tests run the certificate check on small instances: two jobs whose schedule meets the bound
exactly, the same schedule against a smaller bound, two jobs of zero-length tasks whose start
times must differ on each processor, and an instance with three processors. A passing certificate
gives a feasible schedule.
-/

namespace CSLibExtTest.Complexity.NPComplete.TwoProcessorFlowShopMeanFlowTimeMemNP

open MetaMathlibExt.Complexity.NPComplete.TwoProcessorFlowShopMeanFlowTime

-- Jobs `(1, 2)` and `(2, 1)`: job `0` runs on `[0, 1)` and `[1, 3)`, job `1` on `[1, 3)` and
-- `[3, 4)`, so the completion times `3` and `4` on processor `1` add up to the bound `7`.
example : accepts (2, [[1, 2], [2, 1]], 7) ([[0, 1], [1, 3]], 0) = true := by decide

-- The schedule passes, so the instance is feasible.
example : TwoProcessorFlowShopMeanFlowTimeFeasible (2, [[1, 2], [2, 1]], 7) :=
  (accepts_sound (c := ([[0, 1], [1, 3]], 0)) (by decide)).2

-- Against the bound `6` the same schedule fails for every slack up to `6`.
example : ∀ s ≤ 6, accepts (2, [[1, 2], [2, 1]], 6) ([[0, 1], [1, 3]], s) = false := by decide

-- Tasks of length `0` do not overlap when they start together, but the start times on each
-- processor must differ.
example : accepts (2, [[0, 0], [0, 0]], 1) ([[0, 0], [0, 0]], 1) = false := by decide
example : accepts (2, [[0, 0], [0, 0]], 1) ([[0, 0], [1, 1]], 0) = true := by decide

-- An instance with three processors fails, whatever the schedule.
example : accepts (3, [[1, 1, 1]], 9) ([[0, 1, 2]], 6) = false := by decide

example : twoProcessorFlowShopMeanFlowTimeDec ∈ Cslib.Complexity.NP :=
  twoProcessorFlowShopMeanFlowTime_mem_NP

end CSLibExtTest.Complexity.NPComplete.TwoProcessorFlowShopMeanFlowTimeMemNP
