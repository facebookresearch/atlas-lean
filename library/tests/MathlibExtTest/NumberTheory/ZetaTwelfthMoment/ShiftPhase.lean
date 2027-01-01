/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ZetaTwelfthMoment.ShiftPhase
import Mathlib.Tactic.Linarith

open MetaMathlibExt.ZetaTwelfthMoment Set

-- The unshifted denominator cancels, leaving the difference of the two heights.
example {u l : ℝ} (hu : 0 < u) (hl : 0 < l) (s t : ℝ) :
    shiftFactor l t s 0 u = s - t := by
  unfold shiftFactor
  rw [add_zero, mul_div_cancel_right₀ _ (by positivity)]

-- At negative shift and equal heights the separation stays nonzero on the overlap.
example {u : ℝ} (hu : u ∈ Icc (2 : ℝ) 4) : 1 ≤ |shiftFactor 1 10 10 (-1) u| := by
  have h := shiftFactor_separation (T := 20) (t := 10) (s := 10) (l := 1) (u := u)
    (e := -1) (by norm_num) (by norm_num) (by simp) ⟨by linarith [hu.1], hu.2⟩
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  norm_num at h
  exact h
