/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Series.MercatorBoundaryLayer
import MathlibExt.Analysis.SpecialFunctions.Log.AlternatingHarmonic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open Filter Finset Real
open scoped Topology

-- The finite geometric identity that Lebl asks to use.
example (n : ℕ) {t : ℝ} (ht : t ≠ -1) :
    ∑ k ∈ range (n + 1), (-t) ^ k = 1 / (1 + t) - (-t) ^ (n + 1) / (1 + t) := by
  rw [← sub_div, eq_div_iff (by intro h; apply ht; linarith)]
  simpa only [sub_neg_eq_add] using geom_sum_mul_neg (-t) (n + 1)

-- All arguments in the printed logarithm series, including the conditionally convergent
-- alternating harmonic endpoint. The finite partial sums, not an unordered sum, converge.
example {x : ℝ} (hx : x ∈ Set.Ioc (-1) 1) :
    Tendsto (fun n : ℕ => ∑ k ∈ range n, (-1 : ℝ) ^ k * x ^ (k + 1) / (k + 1 : ℝ))
      atTop (𝓝 (log (1 + x))) := by
  rcases hx.2.eq_or_lt with rfl | hlt
  · simpa [show (1 : ℝ) + 1 = 2 by norm_num] using Real.tendsto_sum_alternating_harmonic
  · have h := (hasSum_pow_div_log_of_abs_lt_one (x := -x)
      (by rw [abs_neg, abs_lt]; exact ⟨hx.1, hlt⟩)).neg.tendsto_sum_nat
    simp only [neg_neg, sub_neg_eq_add] at h
    apply h.congr; intro n
    apply sum_congr rfl; intro k _
    rw [show -x = (-1 : ℝ) * x by ring, mul_pow, pow_succ (-1 : ℝ)]; ring

-- On a fixed half-radius the large-scale implication makes the remainder vanish.
example : Tendsto (fun n : ℕ => -log (1 - 1 / 2) -
    ∑ k ∈ range n, (1 / 2 : ℝ) ^ (k + 1) / (k + 1 : ℝ)) atTop (𝓝 0) := by
  apply (tendsto_mercator_error_zero_iff (r := fun _ => 1 / 2) (by norm_num [Set.mem_Ico])).mpr
  exact (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (by norm_num)

-- Approaching r=1 at distance 1/(n+1) is too fast: the error no longer vanishes.
example : let r := fun n : ℕ => 1 - 1 / ((n : ℝ) + 1)
    ¬ Tendsto (fun n : ℕ => -log (1 - r n) - ∑ k ∈ range n, r n ^ (k + 1) / (k + 1 : ℝ))
      atTop (𝓝 0) := by
  intro r he
  have hr (n : ℕ) : r n ∈ Set.Ico 0 1 := by
    dsimp [r]; constructor
    · apply sub_nonneg.mpr; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    · linarith [show 0 < 1 / ((n : ℝ) + 1) by positivity]
  have hc := (tendsto_mercator_error_zero_iff hr).mp he
  obtain ⟨n, hn⟩ := (hc.eventually (eventually_gt_atTop 1)).exists
  dsimp [r] at hn
  have hle : (n : ℝ) / (n + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  linarith [show (n : ℝ) * (1 - (1 - 1 / (n + 1))) = n / (n + 1) by ring]

-- Divergence forces the argument to lie within distance 1/n of the singularity eventually.
example {r : ℕ → ℝ} (hr : ∀ n, r n ∈ Set.Ico 0 1)
    (he : Tendsto (fun n : ℕ => -log (1 - r n) -
      ∑ k ∈ range n, r n ^ (k + 1) / (k + 1 : ℝ)) atTop atTop) :
    ∀ᶠ n in atTop, 1 - r n < 1 / (n : ℝ) := by
  have hs := (tendsto_mercator_error_atTop_iff hr).mp he
  filter_upwards [eventually_gt_atTop (0 : ℕ), hs.eventually_lt_const zero_lt_one] with n hn h
  exact (lt_div_iff₀ (Nat.cast_pos.mpr hn)).mpr (by simpa only [mul_comm] using h)

-- At distance 1/(n+1)^2, the Euler constant correction applies to a diverging remainder.
example : let r := fun n : ℕ => 1 - 1 / ((n : ℝ) + 1) ^ 2
    Tendsto (fun n : ℕ => -log (1 - r n) - ∑ k ∈ range n, r n ^ (k + 1) / (k + 1 : ℝ))
      atTop atTop ∧
    Tendsto (fun n : ℕ => -log (1 - r n) - (∑ k ∈ range n, r n ^ (k + 1) / (k + 1 : ℝ)) +
      log (n * (1 - r n))) atTop (𝓝 (-eulerMascheroniConstant)) := by
  intro r
  have hr (n : ℕ) : r n ∈ Set.Ico 0 1 := by
    dsimp [r]; constructor
    · apply sub_nonneg.mpr; rw [div_le_one (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    · linarith [show 0 < 1 / ((n : ℝ) + 1) ^ 2 by positivity]
  suffices hs : Tendsto (fun n : ℕ => n * (1 - r n)) atTop (𝓝 0) from
    ⟨(tendsto_mercator_error_atTop_iff hr).mpr hs, tendsto_mercator_error_add_log_scale hr hs⟩
  have hn := (tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop (R := ℝ)))
  apply squeeze_zero (fun n => mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hr n).2.le)) _
    (hn.const_div_atTop 1)
  intro n; dsimp [r]; have hp : 0 < (n : ℝ) + 1 := by positivity
  field_simp; nlinarith
