/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianAngleMixDetection
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- For `0 ≤ a ≤ π/2`, integrate the analog product on the wedge where both
-- projections are positive. Symmetry gives the matching opposite wedge.
-- Four times the positive-wedge integral minus the signed full-circle integral
-- equals twice the normalized reading `F(a) = cos a + a sin a`; divide by two to
-- get `F(a)`. The identity itself holds for every real `a`.
open Real in
example (a : ℝ) :
    let A := fun t : ℝ => t*sin a/2-sin (2*t+a+π/2)/4
    (∀ t,HasDerivAt A (cos t*sin (t+a)) t) ∧
      4*(A (π/2)-A (-a))-π*sin a=2*(cos a+a*sin a) := by
  intro A; constructor
  · intro t
    have inner : HasDerivAt (fun x : ℝ => 2*x+a+π/2) 2 t := by
      convert (((hasDerivAt_id t).const_mul 2).add_const a).add_const (π/2) using 1 <;> norm_num
    have raw := (((hasDerivAt_id t).mul_const (sin a)).div_const 2).sub
      (((hasDerivAt_sin _).comp t inner).div_const 4)
    convert raw using 1
    · rfl
    · simp only [one_mul]
      rw [cos_add_pi_div_two,show 2*t+a=t+(t+a) by ring,sin_add t (t+a),sin_add t a,cos_add t a]
      linear_combination (sin a/2)*(sin_sq_add_cos_sq t)
  · dsimp only [A]; rw [show 2*(π/2)+a+π/2=(a+π/2)+π by ring,
      show 2*(-a)+a+π/2= -a+π/2 by ring,sin_add_pi,sin_add_pi_div_two,sin_add_pi_div_two,cos_neg]; ring
