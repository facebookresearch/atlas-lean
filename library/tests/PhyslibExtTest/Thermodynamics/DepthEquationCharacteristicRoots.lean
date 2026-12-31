/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.Thermodynamics.DepthEquationCharacteristicRoots
import Mathlib.Tactic.NormNum

/-!
# Tests for `PhyslibExt.Thermodynamics.DepthEquationCharacteristicRoots`

Concrete checks exercising `HeatConduction.depth_equation_characteristic_roots`.
-/

namespace PhyslibExtTest.Thermodynamics.DepthEquationCharacteristicRoots

open HeatConduction

-- Unit example: k = 1/2, β = 1, ω = 1 gives roots ±(1 + i).
example :
    let a : ℂ := (1 + Complex.I) * ((1 : ℝ) : ℂ)
    a ≠ -a ∧
      (((1 / 2 : ℝ) : ℂ) * a ^ 2 - Complex.I * ((1 : ℝ) : ℂ) = 0) ∧
      (((1 / 2 : ℝ) : ℂ) * (-a) ^ 2 - Complex.I * ((1 : ℝ) : ℂ) = 0) ∧
      (((1 / 2 : ℝ) : ℂ) * (0 : ℂ) ^ 2 - Complex.I * ((1 : ℝ) : ℂ) ≠ 0) := by
  have h := depth_equation_characteristic_roots (k := (1 / 2 : ℝ)) (ω := 1) (β := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  dsimp only at h
  refine ⟨h.1, (h.2 _).mpr (Or.inr rfl), (h.2 _).mpr (Or.inl rfl), ?_⟩
  intro hz
  rcases (h.2 0).mp hz with h0 | h0
  · have := congrArg Complex.im h0
    simp at this
  · have := congrArg Complex.im h0
    simp at this

-- Scaled example: k = 2, β = 3, ω = 36 gives roots ±(3 + 3i).
example :
    let a : ℂ := (1 + Complex.I) * ((3 : ℝ) : ℂ)
    a ≠ -a ∧ ∀ r : ℂ, ((2 : ℝ) : ℂ) * r ^ 2 - Complex.I * ((36 : ℝ) : ℂ) = 0 ↔
      r = -a ∨ r = a :=
  depth_equation_characteristic_roots (k := 2) (ω := 36) (β := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end PhyslibExtTest.Thermodynamics.DepthEquationCharacteristicRoots
