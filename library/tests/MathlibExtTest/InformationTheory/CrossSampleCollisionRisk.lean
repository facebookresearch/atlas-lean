/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CrossSampleCollisionRisk
import Mathlib.Tactic

open InformationTheory Finset

-- Two fair binary sources: using all four comparisons reduces squared risk at
-- the true collision probability by 1/16 relative to the two matched comparisons.
example : let h := fun a b : Bool => if a=b then (1:ℝ) else 0
    let A := fun i j a b => (h i a+h j b)/2
    let B := fun i j a b => (h i b+h j a)/2
    let R := fun t : ℝ => ∑ i : Bool, ∑ j : Bool, ∑ a : Bool, ∑ b : Bool,
      ((1/2:ℝ)*(1/2)*(1/2)*(1/2))*(t*A i j a b+(1-t)*B i j a b-1/2)^2
    R 1 - R (1/2) = 1/16 ∧ R (1/2)=1/16 := by
  intro h A B R
  have gain := (cross_sample_collision_risk (fun _ : Bool => (1/2:ℝ)) (fun _ : Bool => (1/2:ℝ))
    (by intros; norm_num) (by intros; norm_num) h (1/2)).2.1
  constructor
  · change R 1 - R (1/2) = _ at gain; rw [gain]; norm_num [h,Fintype.sum_bool]
  · norm_num [R,A,B,h,Fintype.sum_bool]
