/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Complex.ImageDiscBoundarySeparation

/-!
# Tests for the explicit open disc in the image

The identity map, the non-injective square map, and a perturbation of the identity whose
separation bound `3/4` is smaller than the radius.
-/

open Metric

-- The identity on the unit disc: the bound `1` on the unit circle gives the whole unit disc.
example : ball (0 : ℂ) 1 ⊆ id '' ball 0 1 :=
  AnalyticOnNhd.ball_subset_image_ball_of_le_norm_sub (f := id) (fun _ _ => analyticAt_id)
    one_pos fun z hz => by simpa using hz.ge

-- The square map is not injective on the unit disc; its image still contains the unit disc.
example : ball (0 : ℂ) 1 ⊆ (fun z : ℂ => z ^ 2) '' ball 0 1 := by
  have h := AnalyticOnNhd.ball_subset_image_ball_of_le_norm_sub (f := fun z : ℂ => z ^ 2)
    (p := 0) (r := 1) (δ := 1) (fun _ _ => by fun_prop) one_pos fun z hz => by
      have hz1 : ‖z‖ = 1 := by simpa using hz
      simp [hz1]
  simpa using h

-- For `f z = z + z ^ 2 / 4`, `‖f z‖ ≥ 1 - 1/4` on the unit circle, so the image of the unit disc
-- contains the disc of radius `3/4` about `f 0 = 0`.
example : ball (0 : ℂ) (3 / 4) ⊆ (fun z : ℂ => z + z ^ 2 / 4) '' ball 0 1 := by
  have h := AnalyticOnNhd.ball_subset_image_ball_of_le_norm_sub
    (f := fun z : ℂ => z + z ^ 2 / 4) (p := 0) (r := 1) (δ := 3 / 4)
    (fun _ _ => by fun_prop) one_pos fun z hz => by
      have hz1 : ‖z‖ = 1 := by simpa using hz
      have hsq : ‖z ^ 2 / 4‖ = 1 / 4 := by
        rw [norm_div, norm_pow, hz1]
        norm_num
      have := norm_sub_norm_le z (-(z ^ 2 / 4))
      rw [norm_neg, hsq, hz1, sub_neg_eq_add] at this
      simpa using (by linarith : (3 / 4 : ℝ) ≤ ‖z + z ^ 2 / 4‖)
  simpa using h
