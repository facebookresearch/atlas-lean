/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesReleaseTotalCompletionMemNP

/-!
# Checks for two-machine multipurpose-machine scheduling with release dates

Instances are `((m, jobs, K), release dates)`, each job a list of operations
`(processing time, eligible machines)`; certificate rows are
`((machine, start), completion time, running total)`. Every check runs the verifier on the
encodings of an instance and a certificate.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesReleaseTotalCompletion

open BitstringEncoding

example :
    multipurposeParallelTwoMachinesReleaseTotalCompletionDec ∈ Cslib.Complexity.NP :=
  multipurposeParallelTwoMachinesReleaseTotalCompletion_mem_NP

/-- The verifier on the encodings of an instance and a list of rows. -/
private abbrev run (i : Inst) (rs : List Row) : Bool := verifier (bitEncode i, bitEncode rs)

set_option maxRecDepth 8000

-- Two jobs on different machines with total completion time `2 + 2 = 4`: accepted at the bound
-- `4`, rejected at `3`.
example : run ((2, [[(2, [1])], [(1, [1, 2])]], 4), [0, 1])
    [((1, 0), 2, 2), ((2, 1), 2, 4)] = true := by decide
example : run ((2, [[(2, [1])], [(1, [1, 2])]], 3), [0, 1])
    [((1, 0), 2, 2), ((2, 1), 2, 4)] = false := by decide
-- The same jobs overlapping on machine `1`, with the running totals recomputed, are rejected.
example : run ((2, [[(2, [1])], [(1, [1, 2])]], 4), [0, 1])
    [((1, 0), 2, 2), ((1, 1), 2, 4)] = false := by decide
-- Two equal jobs at the same time on one machine are rejected, although their rows agree on
-- the machine, start and completion time.
example : run ((2, [[(1, [1])], [(1, [1])]], 7), [0, 0])
    [((1, 0), 1, 1), ((1, 0), 1, 2)] = false := by decide
-- Jobs of length `0` occupy no machine time.
example : run ((2, [[(0, [1])], [(0, [1])]], 0), [0, 0])
    [((1, 0), 0, 0), ((1, 0), 0, 0)] = true := by decide
-- A machine outside the job's set, a start before the release date, a wrong running total and
-- a total above `K` are rejected.
example : run ((2, [[(1, [2])]], 5), [0]) [((1, 0), 1, 1)] = false := by decide
example : run ((2, [[(1, [1])]], 5), [2]) [((1, 1), 2, 2)] = false := by decide
example : run ((2, [[(1, [1])], [(1, [2])]], 5), [0, 0])
    [((1, 0), 1, 1), ((2, 0), 1, 1)] = false := by decide
example : run ((2, [[(3, [1])]], 2), [0]) [((1, 0), 3, 3)] = false := by decide
-- Malformed instances are rejected: a machine `3`, a job with two operations, three machines,
-- and a missing release date.
example : run ((2, [[(1, [3])]], 5), [0]) [((3, 0), 1, 1)] = false := by decide
example : run ((2, [[(1, [1]), (1, [2])]], 5), [0]) [((1, 0), 1, 1)] = false := by decide
example : run ((3, [[(1, [1])]], 5), [0]) [((1, 0), 1, 1)] = false := by decide
example : run ((2, [[(1, [1])]], 5), []) [((1, 0), 1, 1)] = false := by decide
-- One row per job is required, and malformed encodings are rejected.
example : run ((2, [[(1, [1])]], 1), [0]) [] = false := by decide
example :
    verifier (bitEncode (((2, [[(1, [1])]], 1), [0]) : Inst), [true, true, true]) = false := by
  decide
example : verifier ([], []) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesReleaseTotalCompletion
