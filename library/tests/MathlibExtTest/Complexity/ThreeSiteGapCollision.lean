/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ThreeSiteGapCollision
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let u := fun x y z : ℝ => y*(x+z); let v := fun x z : ℝ => x*z
    let t := fun x y z : ℝ => x^3+y^3+z^3
    u (1/12) (5/12) (6/12)=u (2/12) (7/12) (3/12) ∧ v (1/12) (6/12)=v (2/12) (3/12) ∧
      t (1/12) (5/12) (6/12)≠t (2/12) (7/12) (3/12) := by norm_num

example (x y z : ℝ) (mass : x+y+z=1) (near : y*(x+z)=35/144) (far : x*z=1/24)
    (three : x^3+y^3+z^3=(1/12:ℝ)^3+(5/12:ℝ)^3+(6/12:ℝ)^3) :
    y=5/12 ∧ ((x=1/12 ∧ z=6/12) ∨ (x=6/12 ∧ z=1/12)) := by
  apply ((three_site_gap_collision (1/12) (5/12) (6/12) (by norm_num) (by norm_num)
    (by norm_num)).2 x y z mass).2.mp
  exact ⟨by norm_num at *; linarith only [near],by norm_num at *; linarith only [far],three⟩
