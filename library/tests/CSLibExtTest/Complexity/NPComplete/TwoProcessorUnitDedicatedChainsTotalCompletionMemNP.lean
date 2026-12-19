/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoProcessorUnitDedicatedChainsTotalCompletionMemNP

/-! # Tests of the total completion time verifier for two dedicated processors -/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitDedicatedChainsTotalCompletion

open BitstringEncoding
open TwoProcessorUnitDedicatedChainsMakespan (TwoProcessorUnitDedicatedChainsInstance)

example : twoProcessorUnitDedicatedChainsTotalCompletionDec ∈ Cslib.Complexity.NP :=
  twoProcessorUnitDedicatedChainsTotalCompletion_mem_NP

private def run (rows : List (List ℕ)) (arcs : List (ℕ × ℕ)) (k : ℕ)
    (indices times : List ℕ) : Bool :=
  verify (bitEncode (((2, rows, k), arcs) : TwoProcessorUnitDedicatedChainsInstance),
    bitEncode (indices, times))

-- Zero jobs still require a positive bound.
example : run [] [] 1 [0] [] = true := by decide
example : run [] [] 0 [0] [] = false := by decide

-- The arc forces different completion times even on disjoint processor sets.
example : run [[0], [1]] [(0, 1)] 3 [0, 1, 2] [1, 2] = true := by decide
example : run [[0], [1]] [(0, 1)] 3 [0, 1, 2] [1, 1] = false := by decide
example : run [[0], [1]] [(0, 1)] 2 [0, 1, 2] [1, 2] = false := by decide

-- Covering the lengths alone must not let a missing index hide a collision.
example : run [[0, 1], [0, 1]] [] 2 [0, 2] [1, 1] = false := by decide
example : run [[0], [0]] [] 2 [0, 1, 2] [1, 1] = false := by decide
example : run [[0], [1]] [] 2 [2, 0, 1] [1, 1] = true := by decide

-- Equal arc entries at distinct positions and repeated processors are rejected.
example : run [[0], [1]] [(0, 1), (0, 1)] 3 [0, 1, 2] [1, 2] = false := by decide
example : run [[0, 0]] [] 1 [0, 1, 2] [1] = false := by decide

example : verify ([true], bitEncode (([0], []) : Certificate)) = false := by decide
example : verify (bitEncode (((2, [], 1), []) : TwoProcessorUnitDedicatedChainsInstance),
    [true]) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitDedicatedChainsTotalCompletion
