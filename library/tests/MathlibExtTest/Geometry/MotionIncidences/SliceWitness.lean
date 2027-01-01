/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.MotionIncidences.SliceWitness

/-! # A linear form containing the motion line of the origin pair -/

namespace MathlibExt.Geometry.MotionIncidences

example : ∃ z w : ℂ, MvPolynomial.aeval (slice z w)
    (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℝ) ≠ 0 := by
  apply slice_witness (MvPolynomial.isHomogeneous_X ℝ _) (MvPolynomial.X_ne_zero _)
    (by decide) (p := 0) (q := 0)
  intro x hx
  rw [MvPolynomial.eval_X]
  have he := congrFun (mem_motion.mp hx) 0
  simpa [intercept, slope] using he

end MathlibExt.Geometry.MotionIncidences
