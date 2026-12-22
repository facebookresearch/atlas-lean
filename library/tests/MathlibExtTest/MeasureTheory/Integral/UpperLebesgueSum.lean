/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Integral.UpperLebesgueSum

open Set MeasureTheory
open scoped ENNReal

-- An empty cell contributes zero, even for a function taking the value infinity.
example : upperLebesgueSum (Measure.dirac ()) (fun _ ↦ (∞ : ℝ≥0∞)) {∅} = 0 := by
  simp [upperLebesgueSum]

-- The one-cell partition is among the competitors in the infimum.
example (f : Unit → ℝ≥0∞) : upperPartitionIntegral (Measure.dirac ()) f ≤
    upperLebesgueSum (Measure.dirac ()) f {univ} := by
  unfold upperPartitionIntegral
  refine iInf_le_of_le {univ} (iInf_le_of_le ?_ (iInf_le_of_le ?_ (iInf_le_of_le ?_ le_rfl)))
  · simp
  · simp
  · simp

-- A genuine overlapping cover still gives an upper bound.
example (f : Bool → ℝ≥0∞) : (∫⁻ x, f x ∂Measure.count) ≤
    upperLebesgueSum Measure.count f {univ, {true}} := by
  apply lintegral_le_upperLebesgueSum _ _ (fun _ _ ↦ MeasurableSet.of_discrete)
  simp

-- With two different heights and unit point weights the exact infimum is five.
example : upperPartitionIntegral (Measure.count : Measure Bool)
    (fun b ↦ if b then (2 : ℝ≥0∞) else 3) = 5 := by
  rw [← lintegral_eq_upperPartitionIntegral _ Measurable.of_discrete 3 (by
    intro b; cases b <;> norm_num)]
  rw [lintegral_count]
  norm_num [tsum_fintype, Fintype.sum_bool]

-- Omitting boundedness can make the infimum strictly larger despite finite total measure.
example : ∃ (μ : Measure ℕ) (f : ℕ → ℝ≥0∞), IsFiniteMeasure μ ∧ Measurable f ∧
    (∫⁻ n, f n ∂μ) < upperPartitionIntegral μ f := by
  obtain ⟨μ, f, hm, hf, _, _, hInt, hUpper⟩ := exists_finite_measure_upperPartitionIntegral_top
  exact ⟨μ, f, hm, hf, hInt.trans_lt (hUpper ▸ (by norm_num : (2 : ℝ≥0∞) < ∞))⟩

-- The unbounded example also rules out a formula for all finite-integral functions.
example : ¬∀ (μ : Measure ℕ) (f : ℕ → ℝ≥0∞), IsFiniteMeasure μ → Measurable f →
    (∫⁻ n, f n ∂μ) ≠ ∞ → (∫⁻ n, f n ∂μ) = upperPartitionIntegral μ f := by
  obtain ⟨μ, f, hm, hf, _, _, hInt, hUpper⟩ := exists_finite_measure_upperPartitionIntegral_top
  intro h
  have he := h μ f hm hf (hInt ▸ (by norm_num : (2 : ℝ≥0∞) ≠ ∞))
  simp [hInt, hUpper] at he

-- On counting measure the bounded example's finite integral and upper sums disagree.
example : ∃ f : ℕ → ℝ≥0∞, (∀ n, f n ≤ 1) ∧
    (∫⁻ n, f n ∂Measure.count) < upperPartitionIntegral Measure.count f := by
  obtain ⟨_, f, _, hb, hInt, hUpper⟩ := exists_bounded_upperPartitionIntegral_count_top
  refine ⟨f, fun n ↦ (hb n).2, ?_⟩
  rw [hInt, hUpper]
  norm_num

example : ¬∀ f : ℕ → ℝ≥0∞, Measurable f → (∀ n, f n ≤ 1) →
    (∫⁻ n, f n ∂Measure.count) = upperPartitionIntegral Measure.count f := by
  obtain ⟨_, f, hf, hb, hInt, hUpper⟩ := exists_bounded_upperPartitionIntegral_count_top
  intro h
  have he := h f hf (fun n ↦ (hb n).2)
  simp [hInt, hUpper] at he
