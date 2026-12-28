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
number `k`. A certificate lists the cells in row-major order, each with the shots of the ball on
it as `(stop, number, direction)`, with directions `0` right, `1` left, `2` down and `3` up. Every
check runs the verifier on the encodings of a board and a certificate.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Herugolf

open BitstringEncoding

example : herugolfDec ∈ Cslib.Complexity.NP := herugolf_mem_NP

/-- The verifier on the encodings of a board and a certificate. -/
private abbrev run (i : Inst) (G : List Entry) : Bool := verifier (bitEncode i, bitEncode G)

set_option maxRecDepth 8000

-- A ball with number `2` reaches the hole two cells to its right: accepted. With number `1` the
-- shot is too short, and with number `3` too long: rejected.
example : run [[4, 0, 1]] [((0, 0), [((2, 0), 0, 0)]), ((1, 0), []), ((2, 0), [])] = true := by
  decide
example : run [[3, 0, 1]] [((0, 0), [((2, 0), 0, 0)]), ((1, 0), []), ((2, 0), [])] = false := by
  decide
example : run [[5, 0, 1]] [((0, 0), [((2, 0), 0, 0)]), ((1, 0), []), ((2, 0), [])] = false := by
  decide
-- Two shots, of lengths `2` and `1`: right, then down into the hole. With water on the first
-- stop: rejected.
example : run [[4, 0, 0], [0, 0, 1]] [((0, 0), [((2, 0), 0, 0), ((2, 1), 1, 2)]), ((1, 0), []),
    ((2, 0), []), ((0, 1), []), ((1, 1), []), ((2, 1), [])] = true := by
  decide
example : run [[4, 0, 2], [0, 0, 1]] [((0, 0), [((2, 0), 0, 0), ((2, 1), 1, 2)]), ((1, 0), []),
    ((2, 0), []), ((0, 1), []), ((1, 1), []), ((2, 1), [])] = false := by
  decide
-- A ball may fly over water.
example : run [[5, 2, 0, 1]] [((0, 0), [((3, 0), 0, 0)]), ((1, 0), []), ((2, 0), []),
    ((3, 0), [])] = true := by
  decide
-- Two balls with disjoint arrows: accepted. Two balls whose arrows cross at the centre: rejected,
-- although each shot is legal on its own.
example : run [[4, 0, 1], [4, 0, 1]] [((0, 0), [((2, 0), 0, 0)]), ((1, 0), []), ((2, 0), []),
    ((0, 1), [((2, 1), 0, 0)]), ((1, 1), []), ((2, 1), [])] = true := by
  decide
example : run [[0, 4, 0], [4, 0, 1], [0, 1, 0]] [((0, 0), []), ((1, 0), [((1, 2), 0, 2)]),
    ((2, 0), []), ((0, 1), [((2, 1), 0, 0)]), ((1, 1), []), ((2, 1), []), ((0, 2), []),
    ((1, 2), []), ((2, 2), [])] = false := by
  decide
-- An arrow over a hole, and a hole that no ball reaches: rejected.
example : run [[4, 1, 1]] [((0, 0), [((2, 0), 0, 0)]), ((1, 0), []), ((2, 0), [])] = false := by
  decide
example : run [[4, 0, 1, 1]] [((0, 0), [((2, 0), 0, 0)]), ((1, 0), []), ((2, 0), []),
    ((3, 0), [])] = false := by
  decide
-- Entries out of row-major order, a missing entry and shots on an empty cell: rejected.
example : run [[4, 0, 1]] [((0, 0), [((2, 0), 0, 0)]), ((2, 0), []), ((1, 0), [])] = false := by
  decide
example : run [[4, 0, 1]] [((0, 0), [((2, 0), 0, 0)]), ((1, 0), [])] = false := by
  decide
example : run [[4, 0, 1]] [((0, 0), [((2, 0), 0, 0)]), ((1, 0), [((2, 0), 0, 0)]),
    ((2, 0), [])] = false := by
  decide
-- Malformed boards (empty, ragged) and malformed encodings are rejected.
example : run [] [] = false := by decide
example : run [[4, 0, 1], [0]] [((0, 0), [((2, 0), 0, 0)]), ((1, 0), []), ((2, 0), []),
    ((0, 1), [])] = false := by
  decide
example : verifier (bitEncode ([[4, 0, 1]] : Inst), [true, true, true]) = false := by decide
example : verifier ([], []) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.Herugolf
