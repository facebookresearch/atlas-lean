/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.MovingSofa.FiveTurnBound.MotionAngles

/-! # Tests of the rotation bound -/

namespace MovingSofa.FiveTurnBound

-- No turn is needed when the set already lies in the unit square.
example : MeasureTheory.volume (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ≤
    ENNReal.ofReal (237 / 100) := by
  refine volume_le_of_rotations _ ((isConnected_Icc zero_le_one).prod (isConnected_Icc zero_le_one))
    (fun _ hz => hz.2) (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    continuous_const continuous_const (by simp) rfl rfl ?_ ?_
  · intro _ z hz
    simpa only [one_mul, zero_mul, sub_zero, zero_add, add_zero] using
      And.intro hz.1.2 (And.intro hz.2.1 (Or.inl hz.1.1 : 0 ≤ z.1 ∨ z.2 ≤ 1))
  · intro z hz
    simpa only [one_mul, zero_mul, sub_zero, add_zero] using hz.1

-- The center may turn along any continuous path of rotations starting at one.
example (c s : unitInterval → ℝ) (hc : Continuous c) (hs : Continuous s)
    (h : ∀ t, c t ^ 2 + s t ^ 2 = 1) (h₀ : c 0 = 1) (h₁ : s 0 = 0) :
    MeasureTheory.volume ({(0, 0)} : Set (ℝ × ℝ)) ≤ ENNReal.ofReal (237 / 100) := by
  refine volume_le_of_rotations _ isConnected_singleton ?_ c s (fun _ => 0) (fun _ => 0)
    hc hs h h₀ h₁ ?_ ?_ <;> simp

end MovingSofa.FiveTurnBound
