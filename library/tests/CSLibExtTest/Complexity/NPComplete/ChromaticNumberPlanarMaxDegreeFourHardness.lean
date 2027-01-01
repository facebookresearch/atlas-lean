/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ChromaticNumberPlanarMaxDegreeFourHardness

/-! # Tests for adding a color bound to a planar 3-colorability instance -/

open MetaMathlibExt.Complexity.NPComplete.ChromaticNumberPlanarMaxDegreeFour

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
    chromaticNumberPlanarMaxDegreeFourDec :=
  satDec_polyManyOneRed_chromaticNumberPlanarMaxDegreeFour

example : addColorBound (0, []) = (1, [], 1) := rfl
example : addColorBound (1, []) = (1, [], 1) := rfl
example : addColorBound (2, [(0, 1)]) = (2, [(0, 1)], 2) := rfl

-- Padding the empty vertex set must not turn a malformed edge list into a valid instance.
example : ¬ WellFormed (addColorBound (0, [(0, 0)])) := by
  intro h
  exact (h.1.2 (0, 0) (by simp [addColorBound])).2.2.1 rfl

example (n : ℕ) (hn : 3 ≤ n) (es : List (ℕ × ℕ)) : addColorBound (n, es) = (n, es, 3) := by
  simp [addColorBound, max_eq_left (show 1 ≤ n by omega), min_eq_right hn]
