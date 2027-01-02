/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.DelayedAutorepressorOscillations

open Real DelayedAutorepressor

-- At gain two the critical linear oscillation has least period 2π/√3.
example : IsLeast {P : ℝ | 0 < P ∧ Function.Periodic (fun t => cos (√3 * t)) P} (2 * π / √3) := by
  have h : (2 : ℝ) ^ 2 - 1 = 3 := by norm_num
  simpa only [h] using (critical_cosine_mode (w := 2) (by norm_num)).2

-- No such period is possible for the nonlinear concentration at the same parameters.
example {τ : ℝ} {x : ℝ → ℝ} (hn : ∀ t, 0 ≤ x t) (hne : ∃ a b, x a ≠ x b)
    (hd : ∀ t, HasDerivAt x
      ((5 * ((2 : ℝ) / 3) ^ ((1 : ℝ) / 5) / 3) / (1 + x (t - τ) ^ 5) - x t) t) :
    ¬ Function.Periodic x (2 * π / √3) := fun hp =>
  (lt_irrefl _) (strict_period_bound (by positivity) hp hn hne hd)
