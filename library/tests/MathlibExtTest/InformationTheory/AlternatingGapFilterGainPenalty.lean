/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.AlternatingGapFilterGainPenalty
import Mathlib.Tactic

open InformationTheory

-- With gaps one and three, both variances one and gain one half, the
-- calendar-averaged prediction variance is 43/20.
example : let F := fun x y : ℝ => (3*x+y+(3^2+1)/2)/4
    F (4/5) (6/5)=43/20 := by
  intro F
  have z := ((alternating_gap_filter_gain_penalty 2 1 1 1 (by norm_num) (by norm_num)
    (by norm_num) (by constructor <;> norm_num)).2.1 (1/2) (by constructor <;> norm_num)).2
  convert z using 1 <;> norm_num [F]
