/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PathwidthChordalDominoMemNP

/-!
# PATHWIDTH of chordal dominoes is in NP
-/

namespace CSLibExtTest.Complexity.NPComplete.PathwidthChordalDominoMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.PathwidthChordalGraphs (PathwidthChordalGraphsInstance)
open MetaMathlibExt.Complexity.NPComplete.PathwidthChordalDomino

example : pathwidthChordalDominoDec ∈ Cslib.Complexity.NP :=
  pathwidthChordalDomino_mem_NP

-- A positive bound is required even if there are no vertices.
example : pathwidthChordalDominoDec
    (bitEncode ((0, [], 0) : PathwidthChordalGraphsInstance)) = false := by
  classical
  simp [pathwidthChordalDominoDec, WellFormed,
    MetaMathlibExt.Complexity.NPComplete.PathwidthChordalGraphs.WellFormed]

-- A repeated edge makes the instance malformed.
example : pathwidthChordalDominoDec
    (bitEncode ((2, [(0, 1), (0, 1)], 1) : PathwidthChordalGraphsInstance)) = false := by
  classical
  simp [pathwidthChordalDominoDec, WellFormed,
    MetaMathlibExt.Complexity.NPComplete.PathwidthChordalGraphs.WellFormed]

-- An undecodable string is rejected.
example : pathwidthChordalDominoDec [] = false := by
  have h : bitDecode (α := PathwidthChordalGraphsInstance) [] = none := by decide
  simp [pathwidthChordalDominoDec, h]

end CSLibExtTest.Complexity.NPComplete.PathwidthChordalDominoMemNP
