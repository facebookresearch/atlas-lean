/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.BuildingPuzzle
meta import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
meta import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
meta import MathlibExt.Computability.BinaryNatEncoding

/-! # Building puzzle certificates: visibility, Latin constraints and malformed inputs -/

open MetaMathlibExt BitstringEncoding Complexity.NPComplete.BuildingPuzzle

example : buildingPuzzleDec ∈ Cslib.Complexity.NP := buildingPuzzle_mem_NP

private def puzzle : BuildingPuzzleInstance :=
  ((3, [[1, 0, 0], [0, 0, 2], [0, 3, 0]]), [2, 2, 1], [2, 1, 3], [3, 1, 2], [1, 2, 2])

private def cert : List ℕ × List (List ℕ) := ([1, 2], [[1, 2, 3], [3, 1, 2], [2, 3, 1]])

-- Different row and column clues. From the right of the second row the middle 1 is hidden.
#guard verify (bitEncode puzzle, bitEncode cert)
#guard !verify (bitEncode ((puzzle.1, [2, 2, 1], [2, 1, 3], [3, 1, 2], [1, 3, 2]) :
  BuildingPuzzleInstance), bitEncode cert)
#guard !verify (bitEncode puzzle, bitEncode (([1, 1], cert.2) : List ℕ × List (List ℕ)))

private def blank : BuildingPuzzleInstance :=
  ((2, [[0, 0], [0, 0]]), [0, 0], [0, 0], [0, 0], [0, 0])

private def accepts (i : BuildingPuzzleInstance) (g : List (List ℕ)) :=
  verify (bitEncode i, bitEncode (([1] : List ℕ), g))

#guard accepts blank [[1, 2], [2, 1]]
#guard !accepts blank [[1, 2], [1, 2]]
#guard !accepts blank [[1, 1], [2, 2]]
#guard !accepts blank [[0, 1], [1, 0]]
#guard !accepts blank [[1, 3], [3, 1]]
#guard !accepts ((2, [[2, 0], [0, 0]]), blank.2) [[1, 2], [2, 1]]
#guard !accepts ((2, [[0], [0, 0]]), blank.2) [[1, 2], [2, 1]]
#guard !accepts (blank.1, [0], blank.2.2) [[1, 2], [2, 1]]
#guard !verify ([], bitEncode cert)
#guard !verify (bitEncode puzzle, [])

#print axioms buildingPuzzle_mem_NP
