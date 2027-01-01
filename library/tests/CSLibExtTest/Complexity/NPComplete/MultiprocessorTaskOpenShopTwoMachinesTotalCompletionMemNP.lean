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

open MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTwoMachinesTotalCompletion

private def shop (b : ℕ) : Input := (2, [[0]], [[1], [1]], b)

-- The jobs start at `0` and `t`, and are complete at `1` and `t + 1`.
private def witness (t : ℕ) : Certificate := ([1, t + 1], [[0], [t]])

example : check (shop 3) (witness 1) = true := by decide
example : check (shop 2) (witness 1) = false := by decide
example : check (shop 3) (witness 0) = false := by decide

-- A zero-duration operation inside another interval occupies no machine time.
example : apart 0 3 1 0 = true := by decide

-- Different lists representing the same set cannot be two stages.
example : shape (2, [[0], [0, 0]], [[0, 0]], 0) = false := by decide

-- Leaving out the second job cannot hide its operation.
example : check (shop 3) ([1], [[0]]) = false := by decide

example : multiprocessorTaskOpenShopTwoMachinesTotalCompletionDec [true] = false := by
  rfl

example : multiprocessorTaskOpenShopTwoMachinesTotalCompletionDec ∈ Cslib.Complexity.NP :=
  multiprocessorTaskOpenShopTwoMachinesTotalCompletion_mem_NP

end CSLibExtTest.Complexity.NPComplete.MultiprocessorTaskOpenShopTwoMachinesTotalCompletion
