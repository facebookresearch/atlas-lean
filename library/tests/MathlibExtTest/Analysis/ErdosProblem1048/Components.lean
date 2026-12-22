/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ErdosProblem1048.Components
import Mathlib.Tactic.IntervalCases

/-!
# Tests for the components of the sublevel set of `zⁿ - rⁿ`

* Every point of the sublevel set of `z² - 4` lies in one of the two rotated root pieces.
* The two rotated root pieces for `z² - 4` are disjoint.
-/

namespace MathlibExtTest.Analysis.ErdosProblem1048.Components

open MathlibExt.Analysis.ErdosProblem1048.Components

/-- Every point of the sublevel set of `z² - 4` lies in one of the two rotated root pieces. -/
example (z : ℂ) (hz : ‖z ^ 2 - ((2 : ℝ) : ℂ) ^ 2‖ ≤ 1) :
    z ∈ rootPiece 2 2 0 ∨ z ∈ rootPiece 2 2 1 := by
  obtain ⟨k, hk, hzk⟩ := (rootPiece_decomposition one_lt_two (n := 2) (by norm_num)).1 z hz
  interval_cases k
  · exact Or.inl hzk
  · exact Or.inr hzk

/-- The two rotated root pieces for `z² - 4` are disjoint. -/
example : Disjoint (rootPiece 2 2 0) (rootPiece 2 2 1) :=
  (rootPiece_decomposition one_lt_two (n := 2) (by norm_num)).2.2.2 0 (by norm_num) 1
    (by norm_num) (by norm_num)

end MathlibExtTest.Analysis.ErdosProblem1048.Components
