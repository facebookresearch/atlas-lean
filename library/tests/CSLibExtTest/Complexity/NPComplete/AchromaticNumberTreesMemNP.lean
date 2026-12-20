/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.AchromaticNumberTreesMemNP

/-!
# Tests for the ACHROMATIC NUMBER OF TREES verifier
-/

namespace MetaMathlibExt.Complexity.NPComplete.AchromaticNumberTrees

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.AchromaticNumber (AchromaticNumberInstance)
open MetaMathlibExt.Complexity.NPComplete.MaximumLeafSpanningTree (VRec)

-- The path `0 - 1 - 2` with the coloring `0, 1, 0`: two colors, both on the edge `(0, 1)`.
private def edges : List (ℕ × ℕ) := [(0, 1), (1, 2)]
private def records : List VRec := [(0, 0, 0, 0), (1, 0, 1, 1), (2, 1, 2, 0)]
private def cert (rs : List VRec) : List Bool :=
  delimit (bitEncode edges) ++ (delimit (bitEncode (2 : ℕ)) ++
    (delimit (bitEncode ([0, 1] : List ℕ)) ++ bitEncode rs))

example : verify (bitEncode ((3, edges, 2) : AchromaticNumberInstance), cert records) = true := by
  decide +kernel

-- Two colors do not reach the bound `3`.
example : verify (bitEncode ((3, edges, 3) : AchromaticNumberInstance), cert records) = false := by
  decide +kernel

-- The record of vertex `2` points to vertex `1` without a larger depth.
example : verify (bitEncode ((3, edges, 2) : AchromaticNumberInstance),
    cert [(0, 0, 0, 0), (1, 0, 1, 1), (2, 1, 1, 0)]) = false := by
  decide +kernel

-- A graph with two components and one edge is not a tree.
example : verify (bitEncode ((3, [(0, 1)], 2) : AchromaticNumberInstance),
    cert records) = false := by
  decide +kernel

example : achromaticNumberTreesDec ∈ Cslib.Complexity.NP :=
  achromaticNumberTrees_mem_NP

end MetaMathlibExt.Complexity.NPComplete.AchromaticNumberTrees
