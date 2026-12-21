/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoProcessorNoWaitFlowShopMaximumLatenessMemNP

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitFlowShopMaximumLateness

open MetaMathlibExt.BitstringEncoding (bitEncode)

private def accepts (i : TwoProcessorNoWaitFlowShopMaximumLatenessInstance) (es : List Entry) :=
  verify (bitEncode i, bitEncode es)

-- Empty schedules pass even for a negative bound. Truncation on either tape fails.
example : accepts ([], (0, 1)) [] = true := by decide
example : verify ([true], []) = false := by decide
example : verify (bitEncode (([], (0, 0)) : TwoProcessorNoWaitFlowShopMaximumLatenessInstance),
    [true]) = false := by decide

-- Zero processing time on the first machine, with the negative bound attained exactly.
example : accepts ([(0, 1, 2)], (0, 1)) [(0, (0, 0, 1), 2, 2)] = true := by decide

-- A late transfer fails even though the finish is on time.
example : accepts ([(0, 1, 2)], (0, 0)) [(0, (0, 1, 2), 2, 2)] = false := by decide

-- Identical jobs can touch at endpoints. Giving them a common tag cannot hide a collision.
private abbrev jobs : TwoProcessorNoWaitFlowShopMaximumLatenessInstance :=
  ([(1, 1, 2), (1, 1, 2)], (1, 0))

example : accepts jobs [(0, (0, 1, 2), 2, 3), (1, (1, 2, 3), 3, 3)] = true := by decide
example : accepts jobs [(0, (0, 1, 2), 2, 3), (0, (0, 1, 2), 2, 3)] = false := by decide
example : accepts jobs [(0, (0, 1, 2), 2, 3), (1, (0, 1, 2), 2, 3)] = false := by decide

-- The noncanonical payload `[false]` for `y⁻` decodes as 2. The job finishes two units early.
example : verify (
    MetaMathlibExt.BitstringEncoding.delimit (bitEncode ([(0, 1, 3)] : List Triple)) ++
    [false, false], bitEncode ([(0, (0, 0, 1), 3, 3)] : List Entry)) = true := by decide

-- Disjoint first operations alone are not sufficient: both second operations occupy [1, 2).
example : accepts ([(1, 1, 2), (0, 1, 2)], (0, 0))
    [(0, (0, 1, 2), 2, 2), (1, (1, 1, 2), 2, 2)] = false := by decide

example : twoProcessorNoWaitFlowShopMaximumLatenessDec ∈ Cslib.Complexity.NP :=
  twoProcessorNoWaitFlowShopMaximumLateness_mem_NP

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitFlowShopMaximumLateness
