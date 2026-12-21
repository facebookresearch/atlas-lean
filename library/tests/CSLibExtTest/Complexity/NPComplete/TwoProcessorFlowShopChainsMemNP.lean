/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoProcessorFlowShopChainsMemNP

/-!
# Tests of the two-processor flow-shop verifier with chain precedence constraints
-/

namespace CSLibExtTest.Complexity.NPComplete.TwoProcessorFlowShopChainsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.TwoProcessorFlowShopChains

example : twoProcessorFlowShopChainsDec ∈ Cslib.Complexity.NP := twoProcessorFlowShopChains_mem_NP

private def accepts (jobs : List (List ℕ)) (es : List (ℕ × ℕ)) (s : List (List ℕ)) (r : List ℕ) :=
  verify (bitEncode (((2, jobs, 4), es) : TwoProcessorFlowShopChainsInstance), bitEncode (s, r))

-- The second job starts exactly at the completion of the first. Repeating an arc is allowed.
example : accepts [[1, 1], [1, 1]] [(0, 1), (0, 1)] [[0, 1], [2, 3]] [0, 1] = true := by
  decide +kernel

-- This would be a valid ordinary flow shop, but the jobs overlap across the arc.
example : accepts [[1, 1], [1, 1]] [(0, 1)] [[0, 1], [1, 2]] [0, 1] = false := by
  decide +kernel

-- At zero duration the ranks, not the start times, distinguish a chain from a cycle.
example : accepts [[0, 0], [0, 0]] [(1, 0)] [[0, 0], [0, 0]] [1, 0] = true := by
  decide +kernel

example : accepts [[0, 0], [0, 0]] [(1, 0), (0, 1)] [[0, 0], [0, 0]] [1, 0] = false := by
  decide +kernel

-- Increasing ranks alone do not rule out a fork or an out-of-range endpoint.
example : accepts [[0, 0], [0, 0], [0, 0]] [(0, 1), (0, 2)]
    [[0, 0], [0, 0], [0, 0]] [0, 1, 2] = false := by
  decide +kernel

example : accepts [[0, 0]] [(0, 1)] [[0, 0]] [0, 1] = false := by
  decide +kernel

example : accepts [] [] [] [] = true := by decide +kernel

-- The noncanonical payload `[false]` also decodes to two processors.
example : verify (delimit (delimit [false] ++ bitEncode (([], 1) : List (List ℕ) × ℕ)),
    delimit []) = true := by decide +kernel

-- No witness can rescue a truncated input.
example (w : List Bool) : verify ([true], w) = false := by
  have h : bitDecode (α := TwoProcessorFlowShopChainsInstance) [true] = none := rfl
  simp [verify, h]

end CSLibExtTest.Complexity.NPComplete.TwoProcessorFlowShopChainsMemNP
