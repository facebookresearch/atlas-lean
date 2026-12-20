/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.LevelCurveCrossings
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.NormNum
import Batteries.Tactic.Lint

open PlanarLevelCurve Set

-- Two consecutive roots of t(t−1), with the derivatives supplied by the product rule.
example : deriv (fun t : ℝ => t * (t - 1)) 0 * deriv (fun t : ℝ => t * (t - 1)) 1 < 0 := by
  have h (t : ℝ) := (hasDerivAt_id t).mul ((hasDerivAt_id t).sub_const 1)
  apply mul_deriv_neg_of_consecutive_zeros zero_lt_one (by fun_prop) (by norm_num) (by norm_num)
    (fun t ht => mul_ne_zero ht.1.ne' (sub_ne_zero.mpr ht.2.ne))
    (h 0).differentiableAt.hasDerivAt (h 1).differentiableAt.hasDerivAt
  · rw [(h 0).deriv]; norm_num
  · rw [(h 1).deriv]; norm_num

-- Reversing the coordinate order reverses the Jacobian sign.
example (p : ℝ × ℝ) : jacobian Prod.snd Prod.fst p = -1 := by
  simp [jacobian, fderiv_fst, fderiv_snd]

#print axioms PlanarLevelCurve.mul_deriv_neg_of_consecutive_zeros
#print axioms PlanarLevelCurve.jacobian_mul_neg_of_consecutive_zeros
#lint only unusedArguments in MathlibExt.Analysis.Calculus.LevelCurveCrossings
