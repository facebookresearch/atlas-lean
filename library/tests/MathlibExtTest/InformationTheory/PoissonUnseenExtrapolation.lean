/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PoissonUnseenExtrapolation
import Mathlib.Tactic

open Real InformationTheory

-- Equal training and future duration at rate log 2 gives discovery risk 3/4.
example : let r := log 2
    let w := fun k : ℕ => exp (-r) * r^k / k.factorial
    let T := fun k : ℕ => if k=0 then (0 : ℝ) else -(-1)^k
    w 0 * (1 - exp (-r)) + (∑' k : ℕ, w k * (T k)^2) = 3 / 4 := by
  intro r w T
  have e := ((poisson_unseen_extrapolation 1 (by norm_num)).1 r
    (log_nonneg (by norm_num))).2
  have x : exp (-(1+1 : ℝ)*r) = 1/4 := by
    rw [show -(1+1 : ℝ)*r = -(r+r) by ring, exp_neg, exp_add]
    simp only [r, exp_log (by norm_num : (0:ℝ)<2)]; norm_num
  rw [x] at e
  norm_num [w,T] at e ⊢
  exact e
