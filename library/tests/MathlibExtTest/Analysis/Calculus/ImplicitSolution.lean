/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Calculus.ImplicitSolution
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Tests for continuous solutions of parametric equations and their derivatives

* `x(t) = t` solves `exp t - exp y = 0`, whose left side is strictly decreasing in `y`, so it is
  continuous.
* The square root solves `y² - s = 0` near `s = 4`, with `F_x(y, s) = 2y` and the derivative `-1`
  in `s`, so its derivative at `4` is `-(-1)/(2 · 2) = 1/4`, as Mathlib's derivative of the square
  root confirms.
-/

namespace MathlibExtTest.Analysis.Calculus.ImplicitSolution

open Filter Topology MathlibExt.Analysis.Calculus

example (t₀ : ℝ) : ContinuousAt (fun t : ℝ => t) t₀ :=
  continuousAt_of_eq_of_strictAnti (G := fun y t => Real.exp t - Real.exp y) (c := fun _ => 0)
    (by fun_prop) (fun t a b hab => by simpa using Real.exp_lt_exp.2 hab) continuousAt_const
    (fun t => by simp)

theorem sqrt_four : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

example : HasDerivAt Real.sqrt (1 / 4) 4 := by
  have key := hasDerivAt_of_implicit (F := fun y s => y ^ 2 - s) (Fx := fun y _ => 2 * y)
    (x := Real.sqrt) (s₀ := 4) (a := -1)
    (Eventually.of_forall fun p => by simpa using (hasDerivAt_pow 2 p.1).sub_const p.2)
    (by fun_prop : Continuous fun p : ℝ × ℝ => 2 * p.1).continuousAt
    (by rw [sqrt_four]; norm_num) Real.continuous_sqrt.continuousAt
    (by
      filter_upwards [lt_mem_nhds (by norm_num : (0 : ℝ) < 4)] with s hs
      rw [Real.sq_sqrt hs.le, Real.sq_sqrt (by norm_num)]
      ring)
    ((hasDerivAt_id' (4 : ℝ)).const_sub (Real.sqrt 4 ^ 2))
  convert key using 1
  rw [sqrt_four]
  norm_num

-- Mathlib's derivative of the square root at `4` agrees.
example : HasDerivAt Real.sqrt (1 / 4) 4 := by
  convert Real.hasDerivAt_sqrt (by norm_num : (4 : ℝ) ≠ 0) using 1
  rw [sqrt_four]
  norm_num

end MathlibExtTest.Analysis.Calculus.ImplicitSolution
