/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Hyperbolic.OrthoschemeVolume

open Real MeasureTheory UpperHalfSpace

namespace MathlibExtTest.Geometry.Hyperbolic.OrthoschemeVolume

/-! The measure lives on the upper half-space. -/

example : hyperbolicVolume {p : ℝ × ℝ × ℝ | p.2.2 ≤ 0} = 0 := hyperbolicVolume_setOf_le_zero

example : hyperbolicVolume {p : ℝ × ℝ × ℝ | p.2.2 = -1} = 0 :=
  measure_mono_null (fun p (hp : p.2.2 = -1) ↦ show p.2.2 ≤ 0 by rw [hp]; norm_num)
    hyperbolicVolume_setOf_le_zero

/-! Orthoschemes. -/

example : hyperbolicVolume (orthoscheme (π / 6) (π / 4)) = ENNReal.ofReal
    ((lobachevsky (π / 6 + π / 4) + lobachevsky (π / 6 - π / 4) +
      2 * lobachevsky (π / 2 - π / 6)) / 4) :=
  hyperbolicVolume_orthoscheme (by positivity) (by linarith [pi_pos]) (by linarith [pi_pos])

example : hyperbolicVolume (orthoscheme (π / 4) (π / 4)) =
    ENNReal.ofReal (lobachevsky (π / 4) / 2) :=
  hyperbolicVolume_orthoscheme_self (by positivity) (by linarith [pi_pos])

/-! Rotations and the reflection. -/

example (p : ℝ × ℝ × ℝ) : reflect (reflect p) = p := by simp [reflect]

example (φ : ℝ) (p : ℝ × ℝ × ℝ) : (rotate φ p).2.2 = p.2.2 := rfl

example (φ : ℝ) :
    hyperbolicVolume (rotate φ ⁻¹' orthoscheme (π / 4) (π / 4)) =
      ENNReal.ofReal (lobachevsky (π / 4) / 2) := by
  rw [(measurePreserving_rotate_hyperbolicVolume φ).measure_preimage
    (measurableSet_orthoscheme _ _).nullMeasurableSet]
  exact hyperbolicVolume_orthoscheme_self (by positivity) (by linarith [pi_pos])

example :
    hyperbolicVolume (reflect ⁻¹' orthoscheme (π / 4) (π / 4)) =
      ENNReal.ofReal (lobachevsky (π / 4) / 2) := by
  rw [measurePreserving_reflect_hyperbolicVolume.measure_preimage
    (measurableSet_orthoscheme _ _).nullMeasurableSet]
  exact hyperbolicVolume_orthoscheme_self (by positivity) (by linarith [pi_pos])

end MathlibExtTest.Geometry.Hyperbolic.OrthoschemeVolume
