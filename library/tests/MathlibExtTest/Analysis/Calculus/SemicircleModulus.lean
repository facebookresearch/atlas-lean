/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.SemicircleModulus

open Set Real SemicircleModulus
open scoped ContDiff

local notation "height" => UpperHalfPlane.semicircleHeight 0 1

-- The upper and lower graphs through (0,1) and (0,-1) on their respective open half-planes.
example : height 0 = 1 ∧ -height 0 = -1 ∧ ∀ x ∈ Ioo (-1 : ℝ) 1, ∀ y : ℝ,
    (0 < y → (x ^ 2 + y ^ 2 = 1 ↔ y = height x)) ∧
    (y < 0 → (x ^ 2 + y ^ 2 = 1 ↔ y = -height x)) := by
  refine ⟨by norm_num [UpperHalfPlane.semicircleHeight],
    by norm_num [UpperHalfPlane.semicircleHeight], ?_⟩
  intro x hx y
  obtain ⟨hp, -, -, he⟩ := branches hx
  constructor
  · intro hy; rw [he]; exact or_iff_left (by linarith)
  · intro hy; rw [he]; exact or_iff_right (by linarith)

-- Interchanging the coordinates gives the smooth left graph through (-1,0), not a graph of y(x).
example {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) : ContDiffAt ℝ ∞ (fun s => -height s) y ∧
    ∀ x : ℝ, x < 0 → (x ^ 2 + y ^ 2 = 1 ↔ x = -height y) := by
  obtain ⟨hp, -, hsm, he⟩ := branches hy
  refine ⟨hsm, fun x hx => ?_⟩
  rw [add_comm, he]; exact or_iff_right (by linarith)

-- At zero displacement the maximum is zero; outside the circle the total height is zero.
example : height 2 = 0 ∧ IsGreatest {z : ℝ | ∃ x ∈ Icc (-1 : ℝ) 1, ∃ y ∈ Icc (-1 : ℝ) 1,
    |x - y| ≤ 0 ∧ |height x - height y| = z} 0 := by
  refine ⟨sqrt_eq_zero_of_nonpos (by norm_num), ?_⟩
  simpa only [min_eq_left zero_le_one, zero_mul, sqrt_zero] using greatest_variation (δ := 0) le_rfl

-- At distance at most 1/5 the greatest change is 3/5 (attained from 4/5 to 1).
example : IsGreatest {z : ℝ | ∃ x ∈ Icc (-1 : ℝ) 1, ∃ y ∈ Icc (-1 : ℝ) 1,
    |x - y| ≤ 1/5 ∧ |height x - height y| = z} (3/5) := by
  have H := greatest_variation (by norm_num : 0 ≤ (1/5 : ℝ))
  have hs : √((1/5 : ℝ) * (2-1/5)) = 3/5 := by
    rw [show (1/5 : ℝ) * (2-1/5) = (3/5)^2 by norm_num, Real.sqrt_sq (by norm_num)]
  simpa only [min_eq_left (by norm_num : (1/5 : ℝ) ≤ 1), hs] using H

-- Once the horizontal displacement allowance exceeds one, the maximum stays one.
example : IsGreatest {z : ℝ | ∃ x ∈ Icc (-1 : ℝ) 1, ∃ y ∈ Icc (-1 : ℝ) 1,
    |x-y| ≤ 2 ∧ |height x-height y| = z} 1 := by
  have H := greatest_variation (δ := 2) (by norm_num)
  norm_num at H; exact H

-- No proposed Lipschitz bound at the right endpoint works, even on a tiny left-hand interval.
example (K : ℝ) (hK : 0 ≤ K) : ∃ x ∈ Icc (-1 : ℝ) 1, 0 < 1-x ∧ 1-x < 1/100 ∧
    K * (1-x) < |height x - height 1| := by
  simpa only [Real.rpow_one] using endpoint_exponent.2 1 (by norm_num) K hK (1/100) (by norm_num)
