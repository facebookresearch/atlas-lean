/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.UnitPrecedenceParallelBatchingTotalCompletionMemNP

/-!
# Tests for the total completion time verifier

Three unit jobs can fill a batch of capacity two and leave the last job for the next batch.
The tests vary the bound, precedence list, and certificate independently.
-/

namespace CSLibExtTest.Complexity.NPComplete.UnitPrecedenceParallelBatchingTotalCompletionMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.UnitPrecedenceParallelBatchingTotalCompletion

private def jobs (es : List (ℕ × ℕ)) (k : ℕ) : List Bool :=
  bitEncode ([(1 : ℕ), 1, 1], (2 : ℕ), es, k)

-- Two predecessors share the first batch. The sum meets the bound exactly.
example : verify (jobs [(0, 2), (1, 2)] 4, certificate 2 [1, 1, 2]) = true := by decide
example : verify (jobs [(0, 2), (1, 2)] 3, certificate 2 [1, 1, 2]) = false := by decide

-- Too many simultaneous completions, a forged capacity, and a precedence tie.
example : verify (jobs [] 4, certificate 2 [1, 1, 1]) = false := by decide
example : verify (jobs [] 4, certificate 3 [1, 1, 1]) = false := by decide
example : verify (jobs [(0, 1)] 4, certificate 2 [1, 1, 2]) = false := by decide

-- Even an increasing assignment cannot excuse a missing transitive edge or a bad index.
example : verify (jobs [(0, 1), (1, 2)] 6, certificate 2 [1, 2, 3]) = false := by decide
example : verify (jobs [(0, 1), (1, 2), (0, 2)] 6, certificate 2 [1, 2, 3]) = true := by decide
example : verify (jobs [(3, 2)] 4, certificate 2 [1, 1, 2]) = false := by decide

-- A noncanonical binary two is legal in the input, but not as an alternative spelling
-- of a batch number that would evade the multiplicity check.
example : verify (delimit (bitEncode [(1 : ℕ), 1, 1]) ++ (delimit [false] ++
    bitEncode (([] : List (ℕ × ℕ)), (4 : ℕ))), certificate 2 [1, 1, 2]) = true := by decide
example : verify (jobs [] 6, delimit (unary 2) ++ (delimit (bitEncode (6 : ℕ)) ++
    (delimit [false] ++ bitEncode [(2 : ℕ), 2]))) = false := by decide

example : verify ([true], certificate 2 [1, 1, 2]) = false := by decide
example : verify (jobs [] 4, certificate 2 [1, 2]) = false := by decide
example : verify (jobs [] 4, certificate 2 [0, 1, 2]) = false := by decide

example : unitPrecedenceParallelBatchingTotalCompletionDec ∈ Cslib.Complexity.NP :=
  unitPrecedenceParallelBatchingTotalCompletion_mem_NP

end CSLibExtTest.Complexity.NPComplete.UnitPrecedenceParallelBatchingTotalCompletionMemNP
