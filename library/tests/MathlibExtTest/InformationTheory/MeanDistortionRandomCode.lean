/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.MeanDistortionRandomCode

open InformationTheory

-- The fallback-only budget is allowed even when the test channel has zero transition masses.
example := mean_distortion_random_code (X := Bool) (Y := Bool) (fun _ => (1:ℝ)/2)
  (fun x y => if x = y then 1 else 0) (fun x y => if x = y then 0 else 1)
  (by norm_num) (by norm_num) (by intros; split <;> norm_num) (by simp)
  (by intros; split <;> norm_num) false 0
