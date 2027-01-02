/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.DelayedDeadtimeCounterCutoff
import Mathlib.Tactic

open InformationTheory Set

-- At attenuation 8/9 the first three levels alias from start three but not from start four.
example : let F:=fun s : ℝ => ∃ c>0,∃ g>0,∃ b : ℝ,∀ n≤2,
      (s+(n:ℕ))*(8/9:ℝ)^n=b-g/(c+s+n)
    F 3 ∧ ¬F 4 := by
  intro F; have rt : Real.sqrt (2*(8/9:ℝ))=4/3 := by
    rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num
  constructor
  · apply (delayed_deadtime_counter_cutoff 3 (8/9) (by norm_num)
      (by constructor <;> norm_num)).1.mpr
    rw [rt]; norm_num
  · intro h; have low := (delayed_deadtime_counter_cutoff 4 (8/9) (by norm_num)
      (by constructor <;> norm_num)).1.mp h; rw [rt] at low; norm_num at low
