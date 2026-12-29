/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTwoMachinesTotalCompletionMemNP

/-!
# Tests of the two-processor MPT open-shop verifier

The two one-stage jobs use the same machine. Their intervals may touch but not overlap, and the
budget counts both completions, not just the makespan.
-/

namespace CSLibExtTest.Complexity.NPComplete.MultiprocessorTaskOpenShopTwoMachinesTotalCompletion

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTwoMachinesTotalCompletion

private def shop (b : ℕ) : Input := (2, [[0]], [[1], [1]], b)

private def witness (t : ℕ) : List Bool :=
  bitEncode (([0, 1, 2], [0, 1, t + 2], [1, t + 1], [[(0, 1)], [(t, t + 1)]]) :
    List ℕ × List ℕ × List ℕ × List (List (ℕ × ℕ)))

section

set_option maxRecDepth 4096

example : verify (bitEncode (shop 3), witness 1) = true := by decide +kernel
example : verify (bitEncode (shop 2), witness 1) = false := by decide +kernel
example : verify (bitEncode (shop 3), witness 0) = false := by decide +kernel

end

-- A zero-duration operation inside another interval occupies no machine time.
example : apart (bitEncode ((0, 3) : ℕ × ℕ)) (bitEncode ((1, 1) : ℕ × ℕ)) = true := by decide

-- Different lists representing the same set cannot be two stages.
example : shape (bitEncode ((2, [[0], [0, 0]], [[0, 0]], 0) : Input))
    (bitEncode ([0, 1, 2] : List ℕ)) = false := by decide

-- Omitting the second job from the index list cannot hide an operation.
example : shape (bitEncode (shop 3)) (bitEncode ([0, 2] : List ℕ)) = false := by decide

example : multiprocessorTaskOpenShopTwoMachinesTotalCompletionDec [true] = false := by
  rfl

example : multiprocessorTaskOpenShopTwoMachinesTotalCompletionDec ∈ Cslib.Complexity.NP :=
  multiprocessorTaskOpenShopTwoMachinesTotalCompletion_mem_NP

end CSLibExtTest.Complexity.NPComplete.MultiprocessorTaskOpenShopTwoMachinesTotalCompletion
