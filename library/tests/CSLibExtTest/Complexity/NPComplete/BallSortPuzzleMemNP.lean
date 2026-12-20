/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.BallSortPuzzleMemNP

/-! # The ball sort puzzle verifier on encoded instances and certificates -/

namespace MetaMathlibExt.Complexity.NPComplete.BallSortPuzzle

open MetaMathlibExt.BitstringEncoding

example : ballSortPuzzleDec ∈ Cslib.Complexity.NP := ballSortPuzzle_mem_NP

-- Reserve one empty bin and move 1 right, 0 left and 1 right. This uses both
-- directions, both destination cases, and both intermediate configurations.
private def puzzle : BallSortPuzzleInstance := (2, 1, [[0, 1], [1, 0]])

private def solution : Cert :=
  ([[]], [[0, 0], [], [1, 1]], [[[0], [1, 0], [1]], [[0, 0], [1], [1]]],
    [(([], [[1, 0]], []), ([0], []), 1, false, true),
     (([], [], [[1]]), ([1], []), 0, true, false),
     (([[0, 0]], [], []), ([], []), 1, true, true)])

example : verify (bitEncode puzzle, bitEncode solution) = true := by decide +kernel

-- No empty bin is available for the same certificate.
example : verify (bitEncode ((2, 0, puzzle.2.2) : BallSortPuzzleInstance), bitEncode solution) =
    false := by decide +kernel

-- Dropping an intermediate configuration breaks the lockstep checks.
example : verify (bitEncode puzzle, bitEncode ((solution.1, solution.2.1,
    solution.2.2.1.tail, solution.2.2.2) : Cert)) = false := by decide +kernel

-- Zero moves are enough here, even without listing all available empty bins.
private def idle : Cert := ([], [[0, 0]], [], [])

example : verify (bitEncode ((2, 1000, [[0, 0]]) : BallSortPuzzleInstance), bitEncode idle) =
    true := by decide +kernel

-- A non-full input bin, a mixed final bin, and malformed frames are all rejected.
example : verify (bitEncode ((2, 0, [[]]) : BallSortPuzzleInstance),
    bitEncode (([], [[]], [], []) : Cert)) = false := by decide +kernel

example : verify (bitEncode puzzle, bitEncode (([], puzzle.2.2, [], []) : Cert)) = false := by
  decide +kernel

example : verify ([true], bitEncode idle) = false := by decide +kernel
example : verify (bitEncode puzzle, [true]) = false := by decide +kernel

#print axioms exists_short_solution
#print axioms ballSortPuzzle_mem_NP

end MetaMathlibExt.Complexity.NPComplete.BallSortPuzzle
