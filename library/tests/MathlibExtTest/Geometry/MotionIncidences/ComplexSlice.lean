/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.MotionIncidences.ComplexSlice

/-! # The origin pair and the third coordinate on the slice -/

namespace MathlibExt.Geometry.MotionIncidences

example : slice (first 0) (second 0) = ![0, 0, Complex.I, 1] := by
  have hz : first 0 = 0 := by apply Complex.ext <;> simp [first]
  have hw : second 0 = 0 := by apply Complex.ext <;> simp [second]
  simp [slice, hz, hw]

example (z w : ℂ) :
    MvPolynomial.aeval (slice z w) (MvPolynomial.X 2 : MvPolynomial (Fin 4) ℝ) = Complex.I := by
  rw [MvPolynomial.aeval_X]
  rfl

end MathlibExt.Geometry.MotionIncidences
