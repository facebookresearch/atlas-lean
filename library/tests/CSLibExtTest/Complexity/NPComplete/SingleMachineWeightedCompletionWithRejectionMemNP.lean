/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SingleMachineWeightedCompletionWithRejectionMemNP

/-!
# Tests of the weighted completion and rejection verifier
-/

namespace CSLibExtTest.Complexity.NPComplete.SingleMachineWeightedCompletionWithRejectionMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.SingleMachineWeightedCompletionWithRejection

example : singleMachineWeightedCompletionWithRejectionDec ∈ Cslib.Complexity.NP :=
  singleMachineWeightedCompletionWithRejection_mem_NP

private def jobs : List (ℕ × ℕ × ℕ) := [(2, 3, 9), (1, 0, 2)]

private def input (k : ℕ) := bitEncode (jobs, k)

private def witness (ids flags starts costs : List ℕ) := bitEncode (ids, flags, starts, costs)

-- Accept the first job for a cost of six, reject the second for two.
private def mixed := witness [0, 1] [1, 0] [0, 0] [0, 6, 8]

example : verify (input 8, mixed) = true := by decide +kernel
example : verify (input 7, mixed) = false := by decide +kernel
example : verify (input 8, witness [0, 1] [1, 0] [0, 0] [0, 5, 8]) = false := by decide +kernel

-- A zero-weight job still occupies the machine. Starting at the boundary is allowed.
example : verify (input 6, witness [0, 1] [1, 1] [0, 2] [0, 6, 6]) = true := by decide +kernel
example : verify (input 6, witness [0, 1] [1, 1] [0, 1] [0, 6, 6]) = false := by decide +kernel
example : verify (input 6, witness [0, 0] [1, 1] [0, 1] [0, 6, 6]) = false := by decide +kernel

-- The noncanonical three-zero encoding of eight is also accepted.
example : verify (delimit (bitEncode jobs) ++ [false, false, false], mixed) = true := by
  decide +kernel

example : verify ([], mixed) = false := by decide +kernel
example : verify (bitEncode (([], 0) : SingleMachineWeightedCompletionWithRejectionInstance),
    witness [] [] [] [0]) = true := by decide +kernel
example : verify
    (bitEncode (([(0, 1, 0)], 0) : SingleMachineWeightedCompletionWithRejectionInstance),
      witness [0] [0] [0] [0, 0]) = false := by decide +kernel

end CSLibExtTest.Complexity.NPComplete.SingleMachineWeightedCompletionWithRejectionMemNP
