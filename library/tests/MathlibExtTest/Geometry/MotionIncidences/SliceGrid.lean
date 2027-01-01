/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.MotionIncidences.SliceGrid

/-! # The coordinate plane and a surface missing the affine chart -/

namespace MathlibExt.Geometry.MotionIncidences

local notation "P" => EuclideanSpace ℝ (Fin 2)
local notation "Poly" => MvPolynomial (Fin 4) ℝ

example (A : Finset P) :
    (traceOn (motions A) {L | Contains (MvPolynomial.X 0 : Poly) L}).card ≤ 4 * A.card :=
  surface_bound A (MvPolynomial.isHomogeneous_X _ _) (MvPolynomial.X_ne_zero _) (by decide)

example (p q : P) : ¬Contains (MvPolynomial.X 3 : Poly) (motion p q) := by
  intro h
  have he := h _ (generators p q).1
  rw [MvPolynomial.eval_X] at he
  exact one_ne_zero he

end MathlibExt.Geometry.MotionIncidences
