/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.WrappedExponentialResolutionGain
import Mathlib.Tactic

open Real MeasureTheory InformationTheory

-- At a period of log two in mean-lifetime units the period-doubling gain
-- is exactly two ninths times the squared period.
example : let I := fun s : ℝ => (∫ x in (0:ℝ)..s,exp (-x)*(1-x-s*exp (-s)/(1-exp (-s)))^2)/
      (1-exp (-s))
    I (2*log 2)-I (log 2)=2*(log 2)^2/9 := by
  intro I
  have h := (wrapped_exponential_resolution_gain (log 2) (log_pos (by norm_num))).2.2.2.1
  apply h.trans; rw [exp_neg,exp_log (by norm_num : (0:ℝ)<2)]; ring
