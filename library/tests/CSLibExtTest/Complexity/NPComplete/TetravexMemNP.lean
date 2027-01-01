/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TetravexMemNP

/-! # Position certificates for Tetravex -/

namespace MetaMathlibExt.Complexity.NPComplete.Tetravex

open MetaMathlibExt.BitstringEncoding

-- In tile order: bottom right, top left, top right, bottom left.
private def positions := bitEncode ([(1, 1), (0, 0), (1, 0), (0, 1)] : List Point)

-- The noncanonical payload `[false]` denotes side length two. Vary the two labels
-- of the top left tile that face its neighbours.
private def square (right bottom : ℕ) :=
  delimit [false] ++ bitEncode ([(3, 0, 0, 4), (0, right, bottom, 0),
    (0, 0, 3, 1), (2, 4, 0, 0)] : List Tile)

example : verify (square 1 2, positions) = true := by decide +kernel
example : verify (square 0 2, positions) = false := by decide +kernel
example : verify (square 1 0, positions) = false := by decide +kernel

-- Equal tiles are distinct occurrences. The certificate must not repeat, omit or
-- put a position outside the board, even when every edge matches.
private def repeated := bitEncode ((2, List.replicate 4 (0, 0, 0, 0)) : TetravexInstance)

example : verify (repeated, positions) = true := by decide
example : verify (repeated, bitEncode [(0, 0), (1, 0), (0, 1), (0, 1)]) = false := by decide
example : verify (repeated, bitEncode [(0, 0), (1, 0), (0, 1)]) = false := by decide
example : verify (repeated, bitEncode [(0, 0), (1, 0), (0, 1), (1, 2)]) = false := by decide

example : verify (bitEncode ((0, []) : TetravexInstance), []) = true := by decide
example : verify (bitEncode ((1, []) : TetravexInstance), []) = false := by decide
example : verify ([true], []) = false := by decide
example : verify (repeated, [true]) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.Tetravex
