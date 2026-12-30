/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.IndefiniteValues.IndependentForm
import Mathlib.Tactic.NormNum

/-! # Integral evaluation and linear images -/

namespace MathlibExt.Dynamics.IndefiniteValues

example (L : ℝ →ₗ[ℚ] ℝ) :
    quadForm (J.map L) (realCol ![2,-1,3]) = L 11 := by
  rw [map_integer_value, standard_value]
  norm_num [realCol]

example : ¬ IndependentImage 0 := by
  rintro ⟨L, h⟩
  apply h 0
  ext i j
  simp

end MathlibExt.Dynamics.IndefiniteValues
