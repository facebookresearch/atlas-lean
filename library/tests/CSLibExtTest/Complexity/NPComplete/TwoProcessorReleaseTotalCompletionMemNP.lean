/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoProcessorReleaseTotalCompletionMemNP

/-!
# Checks for two-machine total completion time
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorReleaseTotalCompletion

open BitstringEncoding

example : twoProcessorReleaseTotalCompletionDec ∈ Cslib.Complexity.NP :=
  twoProcessorReleaseTotalCompletion_mem_NP

-- The two identical jobs may overlap on different machines, but not on one machine.
example : check ([(2, 1), (2, 1)], 6) [(1, 3, 0, 3), (1, 3, 1, 6)] = true := by decide
example : check ([(2, 1), (2, 1)], 6) [(1, 3, 0, 3), (1, 3, 0, 6)] = false := by decide

-- Reusing a running total must not make the two rows indistinguishable.
example : check ([(2, 1), (2, 1)], 3) [(1, 3, 0, 3), (1, 3, 0, 3)] = false := by decide
example : check ([(2, 1), (2, 1)], 5) [(1, 3, 0, 3), (1, 3, 1, 6)] = false := by decide

-- Adjacent intervals are allowed; starting before release is not.
example : check ([(1, 0), (1, 1)], 3) [(0, 1, 1, 1), (1, 2, 1, 3)] = true := by decide
example : check ([(1, 1)], 1) [(0, 1, 0, 1)] = false := by decide
example : check ([(1, 0)], 1) [(0, 1, 2, 1)] = false := by decide
example : check ([(0, 0)], 1) [(0, 0, 0, 0)] = false := by decide
example : check ([], 1) [] = true := by decide
example : check ([], 0) [] = false := by decide

-- The raw verifier checks both decoders and requires one row per job.
example : verify ([], []) = false := by decide
example : verify (bitEncode (([(1, 0)], 1) : Input), [true]) = false := by decide
example : verify (bitEncode (([(1, 0)], 1) : Input), []) = false := by decide
example : verify (bitEncode (([(1, 0)], 1) : Input),
    bitEncode ([(0, 1, 0, 1)] : List Row)) = true := by decide

-- An empty job list with a noncanonical binary representation of the positive bound 2.
example : verify ([false, false], []) = true := by decide

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorReleaseTotalCompletion
