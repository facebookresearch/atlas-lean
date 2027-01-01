/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Calculus.CenteredAverageError
import Mathlib.Topology.Instances.Real.Lemmas

open Filter Set MathlibExt.CenteredMeans
open scoped Topology

local notation "M" => (fun (f : ℝ → ℝ) (x r : ℝ) ↦ (∫ t in x - r..x + r, f t) / (2 * r))

-- Jiří Lebl, *Basic Analysis I*, v6.3, §6.1, Exercise 6.1.11, p. 233. For the constant
-- extension of t² from [−1,1], compute the error at the center for the exercise's reciprocal radii.
example (n : ℕ) : let r := 1 / ((n : ℝ) + 1)
    M (fun t ↦ min (t ^ 2) 1) 0 r = r ^ 2 / 3 := by
  dsimp only
  let r := 1 / ((n : ℝ) + 1)
  have hr : 0 < r := by dsimp [r]; positivity
  have hr₁ : r ≤ 1 := (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr (by linarith)
  have eq : M (fun t ↦ min (t ^ 2) 1) 0 r = M (fun t ↦ 0 + 0 * t + 1 * t ^ 2) 0 r := by
    apply congrArg (fun z : ℝ ↦ z / (2 * r)); apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by linarith : 0 - r ≤ 0 + r)]
    intro t ht
    have hp := mul_nonneg (show 0 ≤ 1 - t by linarith [ht.2]) (show 0 ≤ t + 1 by linarith [ht.1])
    simp [min_eq_left (show t ^ 2 ≤ 1 by nlinarith)]
  change M (fun t ↦ min (t ^ 2) 1) 0 r = r ^ 2 / 3
  exact eq.trans (by simpa using average_quadratic 0 0 1 0 hr)

-- Nonzero endpoints and an interior point: comparison with the line 3x+4 at its midpoint.
example {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 1 3)) (ha : f 1 = 7) (hb : f 3 = 13)
    (h : ∀ x ∈ Ioo (1 : ℝ) 3, ∀ δ > 0, ∃ r ∈ Ioo 0 δ, |f x - M f x r| ≤ (1/5) * r ^ 2) :
    |f 2 - 10| ≤ 3 / 5 := by
  have H := abs_sub_chord_le_of_average_error (m := 3) (d := 4) (by norm_num : (1 : ℝ) < 3) hf
    (by norm_num; exact ha) (by norm_num; exact hb) h (x := 2) (by constructor <;> norm_num)
  norm_num at H ⊢; exact H

-- A line on the interval need not remain a line outside it to pass the arbitrarily-small test.
example (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) : ∃ r ∈ Ioo 0 δ,
    |(1/2 : ℝ) - M (fun t ↦ max 0 t) (1/2) r| ≤ ε * r ^ 2 := by
  have H := (eqOn_chord_iff_small_average_error (f := fun t ↦ max 0 t) (m := 1) (d := 0)
    zero_lt_one (by fun_prop) (by norm_num) (by norm_num)).mp
    (fun t ht ↦ by simpa using max_eq_right ht.1)
  simpa using H (1/2) (by constructor <;> norm_num) ε hε δ hδ

-- For f continuous on [0,1] with zero boundary values, pointwise little-o of r² on the open
-- interval already forces f to vanish.
example {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (h₀ : f 0 = 0) (h₁ : f 1 = 0)
    (h : ∀ x ∈ Ioo (0 : ℝ) 1, Tendsto (fun r ↦ (f x - M f x r) / r ^ 2) (𝓝[>] 0) (𝓝 0)) :
    EqOn f (fun _ ↦ 0) (Icc 0 1) := by
  have H := (eqOn_chord_iff_small_average_error (m := 0) (d := 0) zero_lt_one hf
    (by simpa using h₀) (by simpa using h₁)).mpr
  simp only [zero_mul, zero_add] at H
  apply H
  intro x hx ε hε δ hδ
  have ev := Metric.tendsto_nhds.mp (h x hx) ε hε
  have hp : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have hd : ∀ᶠ r : ℝ in 𝓝[>] 0, r < δ := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)
  obtain ⟨r, hr, hδr, he⟩ := (hp.and (hd.and ev)).exists
  have hpos : 0 < r := hr
  refine ⟨r, ⟨hpos, hδr⟩, ?_⟩
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (sq_pos_of_pos hpos)] at he
  exact ((div_lt_iff₀ (sq_pos_of_pos hpos)).mp he).le

-- A constant below three fails: some admissible function violates the proposed bound.
example : ∃ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) ∧ f 0 = 0 ∧ f 1 = 0 ∧
    (∀ x ∈ Ioo (0 : ℝ) 1, ∀ δ > 0, ∃ r ∈ Ioo 0 δ, |f x - M f x r| ≤ r ^ 2) ∧
    ∃ x ∈ Icc (0 : ℝ) 1, 2 * x * (1 - x) < |f x| := by
  have hn := mt (unit_interval_chord_bound_iff 2).mp (by norm_num)
  push Not at hn; exact hn

-- The matching coefficient three bounds the midpoint by 3/4.
example {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (h₀ : f 0 = 0) (h₁ : f 1 = 0)
    (h : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ δ > 0, ∃ r ∈ Ioo 0 δ, |f x - M f x r| ≤ r ^ 2) :
    |f (1/2)| ≤ 3 / 4 := by
  have H := (unit_interval_chord_bound_iff 3).mpr le_rfl f hf h₀ h₁ h (1/2)
    (by constructor <;> norm_num)
  norm_num at H ⊢; exact H
