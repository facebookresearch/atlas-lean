/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.UpperHalfPlaneStripMeasure

open UpperHalfPlane MeasureTheory Set MetaMathlibExt

#check @map_toRealProd_restrict_strip
#check @setIntegral_strip_eq_intervalIntegral

-- The change of variables for the indicator of the strip above height `1`.
example : ∫⁻ z in ModularGroup.strip, {w : ℂ | 1 ≤ w.im}.indicator 1 (z : ℂ) =
    ∫⁻ y in Ioi (0 : ℝ), ∫⁻ x in Ico (0 : ℝ) 1, ENNReal.ofReal (y ^ (-2 : ℝ)) *
      {w : ℂ | 1 ≤ w.im}.indicator 1 ((x : ℂ) + y * Complex.I) :=
  setLIntegral_strip_eq (measurable_one.indicator (measurableSet_le measurable_const
    Complex.measurable_im))

-- The coordinates of `i` are `(0, 1)`.
example : toRealProd UpperHalfPlane.I = (0, 1) := by
  simp [toRealProd]
