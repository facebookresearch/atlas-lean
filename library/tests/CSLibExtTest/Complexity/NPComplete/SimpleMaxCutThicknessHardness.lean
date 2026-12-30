/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.SimpleMaxCutThicknessHardness

/-!
# Tests for the reduction to SIMPLE MAX CUT on graphs of bounded thickness
-/

namespace CSLibExtTest.Complexity.NPComplete.SimpleMaxCutThickness

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutThickness

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec (simpleMaxCutThicknessDec 2) :=
  satDec_polyManyOneRed_simpleMaxCutThickness 2 le_rfl

-- The triangle gets two private vertices per edge and the threshold rises from two to eight.
example : transform (3, [(0, 1), (1, 2), (2, 0)], 2) =
    (9, [(0, 3), (1, 6), (3, 6), (1, 4), (2, 7), (4, 7), (2, 5), (0, 8), (5, 8)], 8) := by
  decide

-- Count both orientations when testing the degree bound and reject reversed duplicates.
example : valid (5, [(0, 1), (2, 0), (0, 3)], 1) = true ∧
    valid (5, [(0, 1), (2, 0), (0, 3), (4, 0)], 1) = false ∧
    valid (2, [(0, 1), (1, 0)], 1) = false := by decide

example (k : ℕ) : simpleMaxCutThicknessDec k (reduce [true]) = false := by
  have h : bitDecode (α := SimpleMaxCutThicknessInstance) [true] = none := rfl
  simp [reduce, h, simpleMaxCutThicknessDec, reject, WellFormed]

-- The fixed thickness bound does not replace the positive cut threshold.
example (k : ℕ) : simpleMaxCutThicknessDec k
    (bitEncode ((2, [(0, 1)], 0) : SimpleMaxCutThicknessInstance)) = false := by
  simp [simpleMaxCutThicknessDec, WellFormed]

end CSLibExtTest.Complexity.NPComplete.SimpleMaxCutThickness
