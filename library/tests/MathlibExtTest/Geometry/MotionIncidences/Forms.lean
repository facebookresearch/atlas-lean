/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.MotionIncidences.Forms

/-! # Binary cubics, quaternary quadrics and evaluation on a zero map -/

namespace MathlibExt.Geometry.MotionIncidences

example : Module.finrank ℝ (Forms 2 3) = 4 := finrank_forms 1 3

example : Module.finrank ℝ (Forms 4 2) = 10 := finrank_forms 3 2

example (P : MvPolynomial (Fin 4) ℝ) (x : Fin 2 → ℝ) :
    MvPolynomial.eval x (pull (0 : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) P) =
      MvPolynomial.eval 0 P := eval_pull _ _ _

end MathlibExt.Geometry.MotionIncidences
