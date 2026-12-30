/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MonopolarityTriangleFreePlanarSubcubicMemNP

/-! # Tests for the planar maximum-degree-3 test of MONOPOLARITY on triangle-free graphs -/

namespace MetaMathlibExt.Complexity.NPComplete.MonopolarityTriangleFreePlanarSubcubic

-- The centre `0` of the star with four leaves has the four leaves as neighbours, a leaf only `0`.
example : nbrs [(0, 1), (0, 2), (3, 0), (0, 4)] 0 = [1, 2, 3, 4] := by decide
example : nbrs [(0, 1), (0, 2), (3, 0), (0, 4)] 3 = [0] := by decide
-- Repeated neighbours count once.
example : (nbrs [(0, 1), (1, 0), (0, 2)] 0).dedup.length = 2 := by decide

-- An instance without vertices needs no drawing.
example : check ((0, []), []) = true := by decide +kernel
-- The test rejects before it reads the drawing certificate when an entry is repeated, reversed,
-- a self-loop or out of range, and when a vertex has four neighbours.
example : check ((2, [(0, 1), (0, 1)]), []) = false := by decide +kernel
example : check ((2, [(0, 1), (1, 0)]), []) = false := by decide +kernel
example : check ((2, [(1, 1)]), []) = false := by decide +kernel
example : check ((2, [(0, 2)]), []) = false := by decide +kernel
example : check ((5, [(0, 1), (0, 2), (0, 3), (0, 4)]), []) = false := by decide +kernel

example : monopolarityTriangleFreePlanarSubcubicDec ∈ Cslib.Complexity.NP :=
  monopolarityTriangleFreePlanarSubcubic_mem_NP

end MetaMathlibExt.Complexity.NPComplete.MonopolarityTriangleFreePlanarSubcubic
