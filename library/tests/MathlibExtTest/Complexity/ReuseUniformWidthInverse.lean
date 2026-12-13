/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ReuseUniformWidthInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Compute the unequal-width repeat distance, not just its algebraic
-- mixture formula. For -a≤x≤a≤b, integrate first over the larger uniform
-- error. Subtract the repeat distance averaged equally over the two radii
-- under complete reuse.
open intervalIntegral in
example (a b : ℝ) (pa : 0<a) (ab : a≤b) :
    (∫ x in -a..a,((b+x)^2+(b-x)^2)/(4*b))/(2*a)-(a+b)/3=(b-a)^2/(6*b) := by
  have pb := pa.trans_le ab
  have id x : ((b+x)^2+(b-x)^2)/(4*b)=b/2+(1/(2*b))*x^2 := by field_simp; ring
  simp_rw [id]; rw [integral_add (intervalIntegrable_const) ((by fun_prop : Continuous (fun x : ℝ => 1/(2*b)*x^2)).intervalIntegrable ..),integral_const,integral_const_mul,
    integral_pow]; simp only [smul_eq_mul]; field_simp; ring
