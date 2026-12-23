/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.JigsawPuzzleMemNP
meta import CSLibExt.Complexity.NPComplete.JigsawPuzzleMemNP
meta import MathlibExt.Computability.BinaryNatEncoding
meta import MathlibExt.Computability.Complexity

/-! # JIGSAW PUZZLE verifier checks -/

namespace MetaMathlibExt.Complexity.NPComplete.JigsawPuzzle

open MetaMathlibExt.BitstringEncoding

private def f : Edge := (0, 9)
private def a : Piece := ((1, 5), f, f, f)
private def b : Piece := (f, f, f, (2, 5))
private def puzzle : JigsawPuzzleInstance := ([a, b], 1, 2)

private def cert : List (ℕ × ℕ × ℕ × ℕ) := [(0, 1, 0, 0), (1, 0, 0, 1)]

-- Rotating the first piece brings its tab against the second piece's pocket.
#guard verify (bitEncode puzzle, bitEncode cert)

-- A tab on the boundary is rejected even when there are no adjacent pieces.
#guard !verify (bitEncode (([a], 1, 1) : JigsawPuzzleInstance),
  bitEncode ([(0, 0, 0, 0)] : List (ℕ × ℕ × ℕ × ℕ)))

-- Rotating the first piece twice brings its tab to the bottom of the upper row.
private def verticalPuzzle : JigsawPuzzleInstance := ([a, ((2, 5), f, f, f)], 2, 1)
#guard verify (bitEncode verticalPuzzle,
  bitEncode ([(0, 2, 0, 0), (1, 0, 1, 0)] : List (ℕ × ℕ × ℕ × ℕ)))

-- Both pieces claim the same position.
#guard !verify (bitEncode puzzle,
  bitEncode ([(0, 1, 0, 0), (1, 0, 0, 0)] : List (ℕ × ℕ × ℕ × ℕ)))

-- The opposing tab and pocket have different shapes.
private def wrongShape : JigsawPuzzleInstance := ([a, (f, f, f, (2, 6))], 1, 2)
#guard !verify (bitEncode wrongShape, bitEncode cert)

-- A truncated certificate does not decode.
#guard !verify (bitEncode puzzle, [true])

#print axioms jigsawPuzzle_mem_NP

end MetaMathlibExt.Complexity.NPComplete.JigsawPuzzle
