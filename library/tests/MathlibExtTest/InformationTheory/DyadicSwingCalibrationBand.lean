/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.DyadicSwingCalibrationBand
import Mathlib.Tactic

open InformationTheory Set

-- At first ratio one half, 4/5 is excluded while 8/9 is attainable.
example (B : ℝ) : let D := fun u : ℝ => 2*u/(1+u^2); let W := fun u v : ℝ => 1/u+1/v
    let R := fun u v => 2*W (D u) (D v)/W u v-1
    (∃ u v,u∈Ioo (0:ℝ) 1 ∧ v∈Ioo (0:ℝ) 1 ∧ R u v=1/2 ∧ R (D u) (D v)=B) ↔
      4/5<B ∧ B≤8/9 := by
  intro D W R; apply (dyadic_swing_calibration_band (1/2) B (by constructor <;> norm_num)).1.trans
  norm_num
