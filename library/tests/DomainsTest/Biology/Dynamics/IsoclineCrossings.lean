/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.IsoclineCrossings
import Batteries.Tactic.Lint

open KolmogorovIsocline.FigureEight

-- Inside a lobe, outside the curve, and at its singular zero.
example : f (9, 13) < 0 ∧ 0 < f (6, 14) ∧ f (6, 13) = 0 ∧ g (6, 13) ≠ 0 := by
  norm_num [f, g]

-- A concrete isolating contour at either saddle uses actual winding numbers.
example (x : ℝ) (h : x = 9 ∨ x = 2) :
    ∃ hn, Complex.directionWinding (velocityLoop x (1 / 2)) hn = -1 :=
  poincare_index_eq_neg_one h (by norm_num) (by norm_num)

#print axioms KolmogorovIsocline.field_jacobian_mul_neg
#print axioms KolmogorovIsocline.FigureEight.regular_immersion
#print axioms KolmogorovIsocline.FigureEight.parametrizes_isocline
#print axioms KolmogorovIsocline.FigureEight.lobe_sign
#print axioms KolmogorovIsocline.FigureEight.consecutive_negative_jacobians
#print axioms KolmogorovIsocline.FigureEight.poincare_index_eq_neg_one
#lint only unusedArguments in Domains.Biology.Dynamics.IsoclineCrossings
