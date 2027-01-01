/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.MotionIncidences.ThreeLines

/-! # Quadrics on a repeated line and a reflected pair -/

namespace MathlibExt.Geometry.MotionIncidences

example (L : Line) : ∃ Q : MvPolynomial (Fin 4) ℝ, Q.IsHomogeneous 2 ∧ Q ≠ 0 ∧ Contains Q L := by
  obtain ⟨Q, hQ, hn, ha, _⟩ := quadric_through_three L L L
  exact ⟨Q, hQ, hn, ha⟩

example {Q : MvPolynomial (Fin 4) ℝ} (h : Q.IsHomogeneous 2) (x y : Fin 4 → ℝ)
    (hx : MvPolynomial.eval x Q = 0) (hy : MvPolynomial.eval y Q = 0)
    (hz : MvPolynomial.eval (x + y) Q = 0) : MvPolynomial.eval (-x + y) Q = 0 := by
  simpa [hx, hy, hz] using quadratic_eval h x y (-1)

end MathlibExt.Geometry.MotionIncidences
