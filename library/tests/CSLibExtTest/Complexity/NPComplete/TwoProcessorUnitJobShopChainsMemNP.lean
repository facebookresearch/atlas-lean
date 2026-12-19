/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoProcessorUnitJobShopChainsMemNP

/-! # Two-processor unit job shop: certificate checks -/

namespace CSLibExtTest.Complexity.NPComplete.TwoProcessorUnitJobShopChainsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitJobShopChains

example : twoProcessorUnitJobShopChainsDec ∈ Cslib.Complexity.NP :=
  twoProcessorUnitJobShopChains_mem_NP

-- Two identical jobs may use the same processor at different times, not at the same time.
private def jobs (arcs : List (ℕ × ℕ)) : List Bool :=
  bitEncode (((2, [[(1, 1)], [(1, 1)]], 2), arcs) : TwoProcessorUnitJobShopChainsInstance)

private def witness (label start : ℕ) : List Bool :=
  bitEncode ([(0, [(1, 0)]), (label, [(1, start)])] : List Row)

example : verify (jobs [(0, 1)], witness 1 1) = true := by decide +kernel
example : verify (jobs [(1, 0)], witness 1 1) = false := by decide +kernel
example : verify (jobs [], witness 1 0) = false := by decide +kernel
example : verify (jobs [], witness 0 0) = false := by decide +kernel
example : verify (jobs [], witness 1 2) = false := by decide +kernel

-- Waiting within a job is permitted, but its tasks cannot start simultaneously.
private def single (start : ℕ) : Bool :=
  verify (bitEncode (((2, [[(1, 1), (1, 2)]], 3), []) : TwoProcessorUnitJobShopChainsInstance),
    bitEncode ([(0, [(1, 0), (2, start)])] : List Row))

example : single 2 = true := by decide +kernel
example : single 0 = false := by decide +kernel

-- The empty shop admits the empty schedule. Truncated encodings do not pass.
example : verify (bitEncode (((2, [], 1), []) : TwoProcessorUnitJobShopChainsInstance), []) =
    true := by decide +kernel
example : verify ([true], []) = false := by decide +kernel
example : verify (jobs [], [true]) = false := by decide +kernel

end CSLibExtTest.Complexity.NPComplete.TwoProcessorUnitJobShopChainsMemNP
