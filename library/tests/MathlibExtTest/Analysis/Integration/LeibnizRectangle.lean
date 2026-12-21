/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Integration.LeibnizRectangle

open Set intervalIntegral

-- Joint continuity on a rectangle gives continuity on a non-interval parameter set, too.
example : ContinuousOn (fun y : ℝ => ∫ _x in (0 : ℝ)..2, y) ({0, 2} : Set ℝ) :=
  continuousOn_integral_on_rectangle (f := fun _ y => y) (by norm_num) continuous_snd.continuousOn

-- Differentiate at the left endpoint of the parameter interval. The integration length is two.
example : HasDerivWithinAt (fun y : ℝ => ∫ _x in (0 : ℝ)..2, y) (2 : ℝ) (Icc 0 1) 0 := by
  simpa using (hasDerivWithinAt_integral_on_rectangle (a := 0) (b := 2) (c := 0) (d := 1)
    (f := fun _ y => y) (p := fun _ _ => 1) (by norm_num) continuous_snd.continuousOn
    continuousOn_const (fun _ _ y _ => (hasDerivAt_id y).hasDerivWithinAt) (by simp : (0 : ℝ) ∈ Icc 0 1))

-- A singleton parameter interval need not have a uniquely determined derivative.
example : ContDiffOn ℝ 1 (fun y : ℝ => ∫ _x in (0 : ℝ)..1, y) (Icc 2 2) :=
  contDiffOn_one_integral_on_rectangle (a := 0) (b := 1) (c := 2) (d := 2)
    (f := fun _ y => y) (p := fun _ _ => 1) zero_le_one le_rfl continuous_snd.continuousOn
    continuousOn_const (fun _ _ y _ => (hasDerivAt_id y).hasDerivWithinAt)
