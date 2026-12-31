/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.BallSortPuzzleMemNP

/-! # The ball sort puzzle verifier on decoded instances and certificates -/

namespace MetaMathlibExt.Complexity.NPComplete.BallSortPuzzle

example : ballSortPuzzleDec ∈ Cslib.Complexity.NP := ballSortPuzzle_mem_NP

-- Reserve one empty bin and move 1 right, 0 left and 1 right. This uses both
-- directions, both destination cases, and both intermediate configurations.
private def puzzle : BallSortPuzzleInstance := (2, 1, [[0, 1], [1, 0]])

private def solution : Cert :=
  ([[]], [[[0], [1, 0], [1]], [[0, 0], [1], [1]], [[0, 0], [], [1, 1]]])

example : verify (puzzle, solution) = true := by decide +kernel

-- No empty bin is available for the same certificate.
example : verify ((2, 0, puzzle.2.2), solution) = false := by decide +kernel

-- Dropping an intermediate configuration breaks the check of consecutive configurations.
example : verify (puzzle, (solution.1, solution.2.tail)) = false := by decide +kernel

-- Each move goes to another bin that is empty or has a top ball of the same color, and that
-- holds fewer balls than the capacity.
example : moveCheck 3 [[0, 1]] [[0, 1, 1]] = false := by decide +kernel
example : moveCheck 2 [[0], [1]] [[], [1, 0]] = false := by decide +kernel
example : moveCheck 2 [[0], [0]] [[], [0, 0]] = true := by decide +kernel
example : moveCheck 1 [[0], [0]] [[], [0, 0]] = false := by decide +kernel

-- Zero moves are enough here, even without listing all available empty bins.
private def idle : Cert := ([], [])

example : verify ((2, 1000, [[0, 0]]), idle) = true := by decide +kernel

-- A non-full input bin, a reserved bin that is not empty, and a mixed final bin are all rejected.
example : verify ((2, 0, [[]]), idle) = false := by decide +kernel
example : verify ((2, 1, []), ([[0, 0]], [])) = false := by decide +kernel
example : verify (puzzle, idle) = false := by decide +kernel

#print axioms exists_short_solution
#print axioms ballSortPuzzle_mem_NP

end MetaMathlibExt.Complexity.NPComplete.BallSortPuzzle
