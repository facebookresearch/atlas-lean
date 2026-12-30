/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SaturationContinuationDiscriminator
import Mathlib.Tactic

open InformationTheory

-- These two distinct calibrated laws agree at doses 0, 1 and 2.
-- At every integer dose after the second, the hyperbolic reading is larger.
example (n : ℕ) (hn : 2≤n) : 2*(1-(1/2:ℝ)^(n+1))<3*(n+1:ℝ)/(2+(n+1:ℝ)) := by
  have h := (saturation_continuation_discriminator 3 2 2 (1/2) 0 0 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n hn).2
  simpa using h
