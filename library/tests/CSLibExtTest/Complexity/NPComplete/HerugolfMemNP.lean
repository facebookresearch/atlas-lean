/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.HerugolfMemNP

/-!
# Checks for HERUGOLF

Boards are lists of rows of cell codes: `0` empty, `1` hole, `2` water and `k + 2` a ball with
number `k`. A certificate lists the balls in row-major order, each with its cell, its shots and the
state after them, a cell and the length of the next shot. A shot is `(state, direction)`, from the
state before it, with directions `0` right, `1` left, `2` down and `3` up. Every example runs the
verifier's check on a board and a certificate.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Herugolf

example : herugolfDec ∈ Cslib.Complexity.NP := herugolf_mem_NP

-- A ball with number `2` reaches the hole two cells to its right: accepted. With number `1` the
-- shot is too short, and with number `3` too long: rejected, also when the certificate gives the
-- shot length `2`.
example : check [[4, 0, 1]] [((0, 0), [(((0, 0), 2), 0)], ((2, 0), 1))] = true := by decide
example : check [[3, 0, 1]] [((0, 0), [(((0, 0), 1), 0)], ((1, 0), 0))] = false := by decide
example : check [[5, 0, 1]] [((0, 0), [(((0, 0), 3), 0)], ((3, 0), 2))] = false := by decide
example : check [[3, 0, 1]] [((0, 0), [(((0, 0), 2), 0)], ((2, 0), 1))] = false := by decide
example : check [[5, 0, 1]] [((0, 0), [(((0, 0), 2), 0)], ((2, 0), 1))] = false := by decide
-- Two shots, of lengths `2` and `1`: right, then down into the hole. With water on the first
-- stop, or a second shot that does not start where the first one stops: rejected.
example : check [[4, 0, 0], [0, 0, 1]]
    [((0, 0), [(((0, 0), 2), 0), (((2, 0), 1), 2)], ((2, 1), 0))] = true := by decide
example : check [[4, 0, 2], [0, 0, 1]]
    [((0, 0), [(((0, 0), 2), 0), (((2, 0), 1), 2)], ((2, 1), 0))] = false := by decide
example : check [[4, 0, 0], [0, 0, 1]]
    [((0, 0), [(((0, 0), 2), 0), (((1, 1), 1), 0)], ((2, 1), 0))] = false := by decide
-- Shots to the left and up. A shot to the left past the edge is rejected, although truncated
-- subtraction puts its stop on the hole.
example : check [[1, 0, 4]] [((2, 0), [(((2, 0), 2), 1)], ((0, 0), 1))] = true := by decide
example : check [[1], [3]] [((0, 1), [(((0, 1), 1), 3)], ((0, 0), 0))] = true := by decide
example : check [[1, 0, 5]] [((2, 0), [(((2, 0), 3), 1)], ((0, 0), 2))] = false := by decide
-- A ball may fly over water.
example : check [[5, 2, 0, 1]] [((0, 0), [(((0, 0), 3), 0)], ((3, 0), 2))] = true := by decide
-- Two balls with disjoint arrows: accepted. Two balls whose arrows cross at the centre: rejected,
-- although each shot is legal on its own.
example : check [[4, 0, 1], [4, 0, 1]] [((0, 0), [(((0, 0), 2), 0)], ((2, 0), 1)),
    ((0, 1), [(((0, 1), 2), 0)], ((2, 1), 1))] = true := by decide
example : check [[0, 4, 0], [4, 0, 1], [0, 1, 0]] [((1, 0), [(((1, 0), 2), 2)], ((1, 2), 1)),
    ((0, 1), [(((0, 1), 2), 0)], ((2, 1), 1))] = false := by decide
-- An arrow over a hole, and a hole that no ball reaches: rejected.
example : check [[4, 1, 1]] [((0, 0), [(((0, 0), 2), 0)], ((2, 0), 1))] = false := by decide
example : check [[4, 0, 1, 1]] [((0, 0), [(((0, 0), 2), 0)], ((2, 0), 1))] = false := by decide
-- Entries out of row-major order, a missing entry, an entry for an empty cell and a ball without
-- shots: rejected.
example : check [[4, 0, 1], [4, 0, 1]] [((0, 1), [(((0, 1), 2), 0)], ((2, 1), 1)),
    ((0, 0), [(((0, 0), 2), 0)], ((2, 0), 1))] = false := by decide
example : check [[4, 0, 1], [4, 0, 1]] [((0, 0), [(((0, 0), 2), 0)], ((2, 0), 1))] = false := by
  decide
example : check [[4, 0, 1]] [((0, 0), [(((0, 0), 2), 0)], ((2, 0), 1)),
    ((1, 0), [(((1, 0), 1), 0)], ((2, 0), 0))] = false := by decide
example : check [[4, 0, 1]] [((0, 0), [], ((0, 0), 2))] = false := by decide
-- Malformed boards (empty, ragged) are rejected.
example : check [] [] = false := by decide
example : check [[4, 0, 1], [0]] [((0, 0), [(((0, 0), 2), 0)], ((2, 0), 1))] = false := by decide

end MetaMathlibExt.Complexity.NPComplete.Herugolf
