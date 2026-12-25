/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SelbergClassDerivativeAPointsLandauDisks

open Metric MetaMathlibExt

-- With no zeros to subtract, the bound holds even at the center.
example {f : ℂ → ℂ} {c : ℂ} {M R : ℝ} (hR : 0 < R) (hM : 0 < M)
    (hf : AnalyticOnNhd ℂ f (closedBall c (4 * R)))
    (hb : ∀ z ∈ closedBall c (4 * R), ‖f z‖ ≤ ‖f c‖ * Real.exp M)
    (hn : ∀ z ∈ closedBall c R, f z ≠ 0) : ‖logDeriv f c‖ ≤ 8 * M / R := by
  have hc := hn c (mem_closedBall_self hR.le)
  have hs (z : ℂ) : z ∈ (∅ : Finset ℂ) ↔ z ∈ closedBall c R ∧ f z = 0 := by
    simp only [Finset.notMem_empty, false_iff, not_and]
    exact hn z
  simpa using (zero_count_and_norm_logDeriv_sub_le hR hM hf hc hb hs).2 c
    (mem_closedBall_self (by positivity)) hc
