/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MinimumCutLinearArrangementPlanarMaxDegreeThreeMemNP

/-! # Tests for the planar maximum-degree-3 test of MINIMUM CUT LINEAR ARRANGEMENT -/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementPlanarMaxDegreeThree

-- The vertex `0` of the star with four leaves is an endpoint of four entries, a leaf of one.
example : incident [(0, 1), (0, 2), (3, 0), (0, 4)] 0 = 4 := by decide
example : incident [(0, 1), (0, 2), (3, 0), (0, 4)] 3 = 1 := by decide

-- An instance without vertices needs no drawing.
example : test ((0, [], 1), []) = true := by decide +kernel
-- The test rejects before it reads the drawing certificate when the bound is not positive, when
-- an entry is repeated, reversed, a self-loop or out of range, and when a vertex has degree 4.
example : test ((1, [], 0), []) = false := by decide +kernel
example : test ((2, [(0, 1), (0, 1)], 1), []) = false := by decide +kernel
example : test ((2, [(0, 1), (1, 0)], 1), []) = false := by decide +kernel
example : test ((2, [(1, 1)], 1), []) = false := by decide +kernel
example : test ((2, [(0, 2)], 1), []) = false := by decide +kernel
example : test ((5, [(0, 1), (0, 2), (0, 3), (0, 4)], 1), []) = false := by decide +kernel

example : minimumCutLinearArrangementPlanarMaxDegreeThreeDec ∈ Cslib.Complexity.NP :=
  minimumCutLinearArrangementPlanarMaxDegreeThree_mem_NP

end MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementPlanarMaxDegreeThree
