/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MordellCurvesTwoEighteenOneSixtyTwo

open MetaMathlibExt

example {x y : ℤ} (h : y ^ 2 = x ^ 3 - 18) : x = 3 ∧ y.natAbs = 3 := by
  obtain ⟨hx, hy | hy⟩ := (mordell_curves_two_eighteen_one_six_two_integer_points.2.1 x y).mp h <;>
    simp [hx, hy]

example : ¬∃ x y : ℤ, y ^ 2 = x ^ 3 - 162 :=
  fun ⟨x, y, h⟩ => mordell_curves_two_eighteen_one_six_two_integer_points.2.2 x y h
