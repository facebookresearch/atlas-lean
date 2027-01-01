/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Streaming.ClockedAlgorithm
import Mathlib.Tactic.NormNum

open MathlibExt.Probability.Streaming

namespace MathlibExtTest.Probability.Streaming

-- Stores the element at position `1` and outputs it.
private def secondElement : ClockedAlgorithm (Fin 2) Unit 1 where
  init _ := 0
  step _ i q a := if i = 1 then a else q
  out _ q := (q : ℕ)

-- The first element is at position `0`, so the second one counts.
example : secondElement.output () [0, 1, 0] = 1 := by simp [secondElement, ClockedAlgorithm.output]
example : secondElement.output () [1, 0, 1] = 0 := by simp [secondElement, ClockedAlgorithm.output]

-- Stores each element and outputs the last one.
private def lastElement : StreamingAlgorithm (Fin 2) Unit 1 where
  init _ := 0
  step _ _ a := a
  out _ q := (q : ℕ)

example : (ClockedAlgorithm.ofStreaming lastElement).failProb (fun _ y => y = 1) [0, 1] = 0 := by
  simp [ClockedAlgorithm.failProb, ClockedAlgorithm.output, ClockedAlgorithm.ofStreaming,
    lastElement]

-- Outputs `1` if its random bits are all `true`, not counting the one at position `0`, and `0`
-- otherwise.
private def allTrue : FreshCoinAlgorithm (Fin 2) Bool 1 where
  init c := if c then 1 else 0
  step i q _ c := if i = 0 ∨ c then q else 0
  out q c := if c then (q : ℕ) else 0

-- One element: the bits for the initial state and for the output count, and they are independent.
example : allTrue.failProb (fun _ y => y = 0) [0] = 1 / 4 := by
  simp only [FreshCoinAlgorithm.failProb, allTrue, List.foldrIdx_cons, List.foldrIdx_nil,
    Fintype.expect_eq_sum_div_card, Fintype.sum_bool]
  norm_num

-- Two elements: the bit at position `1` counts too.
example : allTrue.failProb (fun _ y => y = 0) [0, 1] = 1 / 8 := by
  simp only [FreshCoinAlgorithm.failProb, allTrue, List.foldrIdx_cons, List.foldrIdx_nil,
    Fintype.expect_eq_sum_div_card, Fintype.sum_bool]
  norm_num

end MathlibExtTest.Probability.Streaming
