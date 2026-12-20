/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.UnknownSignGaussianTest
import Mathlib.Tactic

open Real InformationTheory

-- At zero, the unit-shift mixture has likelihood ratio exp(-1/2), so randomizing the
-- answer with probability one half wastes exactly half the likelihood gap.
example : let f := fun x : ℝ => exp (-(x^2)/2)
    let g := fun x => (f (x-1)+f (x+1))/2
    let L := fun t : ℝ => t*f 0+(1-t)*g 0
    g 0 < f 0 ∧ L (1/2)-g 0 = (1-exp (-1/2))/2 := by
  intro f g L
  have ratio := (unknown_sign_gaussian_test 1 (by norm_num)).1 0
  change g 0 / f 0 = _ at ratio
  have f0 : f 0 = 1 := by norm_num [f]
  rw [f0,div_one] at ratio
  norm_num only [one_pow,one_mul,cosh_zero,mul_one] at ratio
  constructor
  · rw [ratio,f0]; exact exp_lt_one_iff.mpr (by norm_num)
  · dsimp only [L]; rw [ratio,f0]; ring
