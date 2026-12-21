/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.UnitOpenShopChainsWeightedCompletionMemNP

/-!
# Tests of the weighted unit open-shop verifier
-/

namespace CSLibExtTest.Complexity.NPComplete.UnitOpenShopChainsWeightedCompletionMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.UnitOpenShopChainsWeightedCompletion
open MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitFlowShopChainsTardiness
  (TwoProcessorUnitFlowShopChainsTardinessInstance)

example : unitOpenShopChainsWeightedCompletionDec ∈ Cslib.Complexity.NP :=
  unitOpenShopChainsWeightedCompletion_mem_NP

private def accepts (i : TwoProcessorUnitFlowShopChainsTardinessInstance)
    (js a b r : List ℕ) := verify (bitEncode i, bitEncode (js, a, b, r))

example : accepts ([], [], 0) [] [] [] [0] = true := by decide

-- Opposite machine orders, with the same completion time for both jobs.
example : accepts ([3, 2], [], 10) [0, 1] [0, 1] [1, 0] [0, 6, 10] = true := by decide
example : accepts ([3, 2], [], 9) [0, 1] [0, 1] [1, 0] [0, 6, 10] = false := by decide
example : accepts ([3, 2], [], 9) [0, 1] [0, 1] [1, 0] [0, 6, 9] = false := by decide
example : accepts ([3, 2], [], 9) [0] [0, 1] [1, 0] [0, 6] = false := by decide

-- Repeating the same arc preserves the relation. Sharing only a tail does not form chains.
example : accepts ([0, 1], [(0, 1), (0, 1)], 4) [0, 1] [1, 2] [0, 3] [0, 0, 4] = true := by
  decide +kernel
example : accepts ([0, 0, 0], [(0, 1), (0, 2)], 0) [0, 1, 2] [0, 2, 3] [1, 3, 2]
    [0, 0, 0, 0] = false := by decide +kernel

-- A precedence violation, a machine collision and concurrent operations of one job.
example : accepts ([0, 0], [(0, 1)], 0) [0, 1] [0, 1] [1, 0] [0, 0, 0] = false := by decide
example : accepts ([0, 0], [], 0) [0, 1] [0, 0] [1, 2] [0, 0, 0] = false := by decide
example : accepts ([0], [], 0) [0] [0] [0] [0, 0] = false := by decide

-- Noncanonical binary weight two, followed by empty arcs and bound four.
example : verify (delimit (delimit [false]) ++ (delimit [] ++ bitEncode (4 : ℕ)),
    bitEncode (([0], [0], [1], [0, 4]) : List ℕ × List ℕ × List ℕ × List ℕ)) = true := by decide
example : verify ([true], []) = false := by decide

end CSLibExtTest.Complexity.NPComplete.UnitOpenShopChainsWeightedCompletionMemNP
