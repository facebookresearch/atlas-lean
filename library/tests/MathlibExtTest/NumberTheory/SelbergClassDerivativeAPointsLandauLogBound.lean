/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SelbergClassDerivativeAPointsLandauLogBound

open Complex Metric MetaMathlibExt

-- The boundary of the smaller disk is included.
example {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (ball 0 4))
    (hn : ∀ w ∈ ball (0 : ℂ) 4, f w ≠ 0)
    (hb : ∀ w ∈ ball (0 : ℂ) 4, ‖f w‖ ≤ ‖f 0‖ * Real.exp 1) :
    ‖logDeriv f 1‖ ≤ 2 := by
  have h := norm_logDeriv_le_of_ne_zero_on_ball (z := 1) (by norm_num) (by norm_num)
    hf hn hb (by norm_num [mem_closedBall])
  norm_num at h
  exact h
