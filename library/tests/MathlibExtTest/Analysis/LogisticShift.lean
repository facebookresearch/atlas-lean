/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.LogisticShift
import Mathlib.Tactic

/-! # Checks of the logistic shift at zero and at large times -/

open Real Function Filter Topology
open MathlibExt.Analysis.LogisticShift

namespace MathlibExtTest.LogisticShift

-- Exact first step, followed by logarithmic bounds holding for every n, including n = 0.
example (n : ℕ) : shift 0 = 1/2 ∧
    log (1 + (n : ℝ)/2) ≤ shift^[n] 0 ∧ shift^[n] 0 ≤ log (1 + n) := by
  obtain ⟨lo, hi⟩ := exp_iterate_bounds 0 n
  rw [exp_zero, sigmoid_zero] at lo
  rw [exp_zero] at hi
  refine ⟨by norm_num [shift], ?_, ?_⟩
  · rw [← log_exp (shift^[n] 0)]
    exact log_le_log (by positivity) (by linarith)
  · simpa only [log_exp] using log_le_log (exp_pos _) hi

-- Each unit secant has length less than one after the map, yet these lengths tend to one.
example : (∀ x : ℝ, dist (shift (x+1)) (shift x) < 1) ∧
    Tendsto (fun x : ℝ => dist (shift (x+1)) (shift x)) atTop (𝓝 1) := by
  have form y : shift y = y + 1 - sigmoid y := by
    have h := sigmoid_neg y; rw [sigmoid_def, neg_neg] at h; unfold shift; linarith
  constructor
  · intro x
    simpa [Real.dist_eq] using strict_decrease_no_fixed_point.1 (x+1) x (by linarith)
  · have offset : Tendsto (fun x : ℝ => x+1) atTop atTop := tendsto_id.atTop_add tendsto_const_nhds
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_sigmoid_atTop).sub
      (tendsto_sigmoid_atTop.comp offset)
    have lim : Tendsto (fun x : ℝ => 1 + sigmoid x - sigmoid (x+1)) atTop (𝓝 1) := by
      simpa using h
    apply (show Tendsto _ atTop (𝓝 (1 : ℝ)) by simpa only [abs_one] using lim.abs).congr
    intro x; rw [Real.dist_eq, form, form]; congr 1; ring

-- Different starting points synchronize in absolute distance even as both run off to infinity.
example (x y : ℝ) : Tendsto (fun n : ℕ => dist (shift^[n] x) (shift^[n] y)) atTop (𝓝 0) := by
  have h := (logarithmic_escape x).2.2.2.1.dist (logarithmic_escape y).2.2.2.1
  simpa only [dist_self, dist_sub_right] using h

end MathlibExtTest.LogisticShift
