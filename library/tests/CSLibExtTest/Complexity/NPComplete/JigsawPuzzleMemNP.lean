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
#guard verify (puzzle, cert)

-- Swapping the pieces works with three turns of the first piece, but four is out of range.
#guard verify (puzzle, [(1, 2, 0, 0), (0, 3, 0, 1)])
#guard !verify (puzzle, [(1, 2, 0, 0), (0, 4, 0, 1)])

-- A tab on the boundary is rejected even when there are no adjacent pieces.
#guard !verify (([a], 1, 1), [(0, 0, 0, 0)])

-- Rotating the first piece twice brings its tab to the bottom of the upper row.
private def verticalPuzzle : JigsawPuzzleInstance := ([a, ((2, 5), f, f, f)], 2, 1)
#guard verify (verticalPuzzle, [(0, 2, 0, 0), (1, 0, 1, 0)])

-- Both pieces claim the same position.
#guard !verify (puzzle, [(0, 1, 0, 0), (1, 0, 0, 0)])

-- Even matching flat edges do not permit using the same piece twice.
#guard !verify (([(f, f, f, f), (f, f, f, f)], 1, 2), [(0, 0, 0, 0), (0, 0, 0, 1)])

-- The opposing tab and pocket have different shapes.
private def wrongShape : JigsawPuzzleInstance := ([a, (f, f, f, (2, 6))], 1, 2)
#guard !verify (wrongShape, cert)

-- A truncated certificate does not decode.
#guard (bitDecode (α := Certificate) [true]).isNone

#print axioms jigsawPuzzle_mem_NP

end MetaMathlibExt.Complexity.NPComplete.JigsawPuzzle
