/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.FiniteClock
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Filter MathlibExt.Analysis.ODE
open scoped Topology

-- The unbounded parameter has a bounded clock, with a strictly positive, nonconstant speed.
example : ∃ L : ℝ, Tendsto (fun s : ℝ ↦ 1 - Real.exp (-s)) atTop (𝓝 L) := by
  apply exists_clock_limit_of_speed_decay (q := fun s ↦ Real.exp (-s))
    (v := fun s ↦ -Real.exp (-s)) (k := 1) zero_lt_one
  filter_upwards with s
  have h : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-s)) s := by
    simpa using (hasDerivAt_id s).neg.exp
  exact ⟨by simpa using h.const_sub 1, h, (Real.exp_pos _).le, by simp⟩
