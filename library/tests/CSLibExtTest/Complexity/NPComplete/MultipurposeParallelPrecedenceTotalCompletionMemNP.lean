/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MultipurposeParallelPrecedenceTotalCompletionMemNP

/-!
# Tests of the parallel unit-job certificate

Two jobs can share a machine at consecutive times but not at the same time. The examples
exercise the raw certificate, including its redundant time column and its binary sum.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelPrecedenceTotalCompletion

open BitstringEncoding

example : multipurposeParallelPrecedenceTotalCompletionDec ∈ Cslib.Complexity.NP :=
  multipurposeParallelPrecedenceTotalCompletion_mem_NP

private def twoJobs (k : ℕ) (arcs : List (ℕ × ℕ)) : List Bool :=
  bitEncode (α := MultipurposeParallelPrecedenceTotalCompletionInstance)
    ((2, [[(1, [1, 2])], [(1, [1, 2])]], k), arcs)

private def witness (s : List (ℕ × ℕ)) (ts : List ℕ) : List Bool :=
  delimit (bitEncode s) ++ tapeFor ts

example : verify (twoJobs 3 [(0, 1)], witness [(1, 1), (1, 2)] [1, 2]) = true := by decide +kernel
example : verify (twoJobs 2 [], witness [(1, 1), (2, 1)] [1, 1]) = true := by decide +kernel
example : verify (twoJobs 2 [], witness [(1, 1), (1, 1)] [1, 1]) = false := by decide +kernel
example : verify (twoJobs 3 [(1, 0)], witness [(1, 1), (1, 2)] [1, 2]) = false := by decide +kernel
example : verify (twoJobs 2 [], witness [(1, 1), (1, 2)] [1, 2]) = false := by decide +kernel
example : verify (twoJobs 2 [], witness [(1, 1), (1, 2)] [1, 1]) = false := by decide +kernel
example : verify (twoJobs 3 [], witness [(3, 1), (1, 2)] [1, 2]) = false := by decide +kernel
example : verify (twoJobs 3 [(0, 2)], witness [(1, 1), (1, 2)] [1, 2]) = false := by decide +kernel
example : verify (twoJobs 2 [], witness [(1, 0), (1, 1)] [0, 1]) = false := by decide +kernel
example : verify ([], witness [] []) = false := by decide +kernel

-- The input decoder reads both [false] and [false, true] as machine 2. The slot table
-- must not allow this to disguise a duplicate (machine, completion) pair.
example : verify (twoJobs 2 [],
    delimit (delimit (delimit [false] ++ [true]) ++ bitEncode ([(2, 1)] : List (ℕ × ℕ))) ++
      tapeFor [1, 1]) = false := by decide +kernel

-- An incorrect sum in an otherwise consistent certificate.
example : verify (twoJobs 3 [], delimit (bitEncode ([(1, 1), (1, 2)] : List (ℕ × ℕ))) ++
    delimit (bitEncode (2 : ℕ)) ++ bitEncode ([1, 2] : List ℕ)) = false := by decide +kernel

example : verify (bitEncode (α := MultipurposeParallelPrecedenceTotalCompletionInstance)
    ((1, [], 0), []), witness [] []) = true := by decide +kernel

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelPrecedenceTotalCompletion
