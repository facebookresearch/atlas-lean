/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Labor.SafeLocationQueue
import Mathlib.Tactic

/-!
# Tests for the safe-location queue comparison
-/

open Real Set Domains.Economics.Labor.SafeLocationQueue

-- `h(0) = 0`, and `h` is strictly increasing on `[0, ∞)`, so `h(1) < h(2)` and `h(1) > 0`.
example : h 0 = 0 := h_zero
example : h 1 < h 2 :=
  strictMonoOn_h (show (0 : ℝ) ≤ 1 by norm_num) (show (0 : ℝ) ≤ 2 by norm_num) (by norm_num)
example : 0 < h 1 := h_pos one_pos

-- `h` is not the hiring probability `1 − e^{−μ}`: at `μ = 1` it is `1 − 2/e`.
example : h 1 = 1 - 2 * exp (-1) := by simp [h]; ring

-- With `v = 1`, `g₂ = 1/2` and half the firms at location 2, the high queue is `1`.
example : queueHigh 1 (1 / 2) (1 / 2) = 1 := by norm_num [queueHigh]

-- The low queue simplifies on interior splits: with `v = 1`, `g₁ = 0`, `g₂ = 1/2`, `r = 1/2`,
-- `μ₁ = (1/2 − (1/2)(1 − e^{−1})) / (1/2) = e^{−1}`.
example : queueLow 1 0 (1 / 2) (1 / 2) = exp (-1) := by
  rw [queueLow_eq one_pos (by norm_num) (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1)]
  norm_num [queueHigh]
  ring

-- The low queue is positive there.
example : 0 < queueLow 1 0 (1 / 2) (1 / 2) :=
  queueLow_pos one_pos le_rfl (by norm_num) (by norm_num)

-- A scaled fixture `v = 2`, `g₁ = 0`, `g₂ = 1`, `r = 1/2`: `μ₂ = 1` and `μ₁ = a = e^{−1}`, so with
-- `b = e^{−a}` the derivative is `2 (−h(a) + h(1)(1 − b)) = 2a(3b − 2)`; dropping the factor `v`
-- or flipping a sign would change it.
example : HasDerivAt (planOutput 2 0 1)
    (2 * exp (-1) * (3 * exp (-exp (-1)) - 2)) (1 / 2) := by
  have hd := hasDerivAt_planOutput (g₁ := 0) (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1)
  have h2 : queueHigh 2 1 (1 / 2) = 1 := by norm_num [queueHigh]
  have h1 : queueLow 2 0 1 (1 / 2) = exp (-1) := by
    rw [queueLow_eq (by norm_num) (by norm_num) (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1), h2]
    ring
  rw [h1, h2] at hd
  convert hd using 1
  simp only [h]
  ring

-- At a critical point the queues are ordered; the hypothesis is the critical point itself.
example {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hc : HasDerivAt (planOutput 1 0 (1 / 2)) 0 r) :
    queueLow 1 0 (1 / 2) r < queueHigh 1 (1 / 2) r :=
  (queueLow_lt_queueHigh one_pos le_rfl (by norm_num) hr hc).2

-- Equal profits characterize critical points.
example {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (planOutput 1 0 (1 / 2)) 0 r ↔ profitLow 1 0 (1 / 2) r = profitHigh 1 0 (1 / 2) r :=
  hasDerivAt_zero_iff one_pos (by norm_num) hr
