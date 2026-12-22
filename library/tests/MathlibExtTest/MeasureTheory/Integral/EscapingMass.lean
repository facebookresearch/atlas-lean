/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Integral.EscapingMass

open Set Filter MeasureTheory
open scoped Topology

-- A fixed atom loses its pointwise mass even though the total masses tend to one.
example : ∃ f : ℕ → ℕ → ℝ, Tendsto (fun n ↦ f n 0) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ ∫ k, f n k ∂Measure.count) atTop (𝓝 1) := by
  obtain ⟨f, _, _, hf, hi⟩ := exists_pointwise_zero_count_integrals_tendsto_one
  exact ⟨f, hf 0, hi⟩

-- Zero prescribed mass is allowed, as is a large prescribed mass at the very next index.
example : ∃ f g : ℝ → ℝ, (∫ x, f x) = 0 ∧ (∫ x, g x) = 100 ∧ g 1 = 0 := by
  obtain ⟨f, h⟩ := exists_escaping_continuous_prescribed_integrals
    (fun n ↦ 100 * (n : ℝ)) (fun n ↦ mul_nonneg (by norm_num) (Nat.cast_nonneg n))
  refine ⟨f 0, f 1, ?_, ?_, (h 1).2.2.2.1 (by simp)⟩
  · simpa using (h 0).2.2.2.2
  · simpa using (h 1).2.2.2.2

-- One can simultaneously demand a small value at a point and a large genuine integral.
example : ∃ g : ℝ → ℝ, Continuous g ∧ Integrable g ∧ g 0 < 1 / 2 ∧ (50 : ℝ) < ∫ x, g x := by
  obtain ⟨f, hf, hx, hi⟩ := exists_continuous_pointwise_zero_integrals_tendsto_atTop
  obtain ⟨n, hn, hm⟩ := (((hx 0).eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)).and
    (hi.eventually_gt_atTop 50)).exists
  exact ⟨f n, (hf n).1, (hf n).2.1, hn, hm⟩
