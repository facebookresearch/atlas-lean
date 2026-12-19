/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Physics.AngularSampling
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Tests for on-axis angular sampling

These examples apply `MathlibExt.Physics.angular_sampling` with focal length `2` and pixel pitch
`1 / 2`, checking an off-axis inverse projection, the on-axis derivative, and sampling `1 / 4`.
-/

namespace MathlibExtTest.Physics.AngularSampling

open Real

example : arctan ((2 : ℝ) / 2) = π / 4 := by
  have h := MathlibExt.Physics.angular_sampling (f := 2) (p := 1 / 2)
    (by norm_num) (by norm_num)
  exact h.1 2 (π / 4)
    (by simpa only [arctan_one] using neg_pi_div_two_lt_arctan 1)
    (by simpa only [arctan_one] using arctan_lt_pi_div_two 1)
    (by simp)

example : HasDerivAt (fun x : ℝ => arctan (x / 2)) (1 / 2) 0 := by
  exact (MathlibExt.Physics.angular_sampling (f := 2) (p := 1 / 2)
    (by norm_num) (by norm_num)).2.1

example : (1 / 2 : ℝ) * deriv (fun x : ℝ => arctan (x / 2)) 0 = 1 / 4 := by
  have h := (MathlibExt.Physics.angular_sampling (f := 2) (p := 1 / 2)
    (by norm_num) (by norm_num)).2.2
  calc
    _ = (1 / 2 : ℝ) / 2 := h
    _ = 1 / 4 := by norm_num

end MathlibExtTest.Physics.AngularSampling
