/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.Trigonometric.TanBounds

/-! Tests for the bound on the tangent at both endpoints, where it is attained. -/

open Real

example : |tan (π / 4)| ≤ 1 ∧ |tan (-(π / 4))| ≤ 1 :=
  ⟨abs_tan_le_one_of_abs_le_pi_div_four (abs_of_pos (by positivity)).le,
    abs_tan_le_one_of_abs_le_pi_div_four (by rw [abs_neg]; exact (abs_of_pos (by positivity)).le)⟩
