/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.UStatisticHoeffding

/-!
# Tests for Hoeffding's tail bound for U-statistics

* Degree one: `k = n`, the bound `exp (-2 n t² / (b - a)²)` of Hoeffding's inequality for the
  sample mean.
* Degree two on a sample of size five: `k = ⌊5 / 2⌋ = 2`.
* A kernel with values in `[-1, 1]` of degree two: `exp (-⌊n / 2⌋ t² / 2)`.
* The indicator of a measurable set of `m`-tuples: the frequency of the set among the injective
  choices of `m` sample points exceeds its probability by `t` with probability at most
  `exp (-2 ⌊n / m⌋ t²)`.
* Degree three on a sample of size two: `k = 0` and the bound is `1`.
-/

open MeasureTheory ProbabilityTheory Real

namespace MathlibExtTest.Probability.Statistics.UStatisticHoeffding

variable {α : Type*} [MeasurableSpace α]

-- Test section: degree one.
example {n : ℕ} (μ : Measure α) [IsProbabilityMeasure μ] {h : (Fin 1 → α) → ℝ}
    (hh : Measurable h) {a b : ℝ} (hab : ∀ y, h y ∈ Set.Icc a b) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => μ).real
        {x | t ≤ uStatistic h x - ∫ y, h y ∂(Measure.pi fun _ => μ)} ≤
      exp (-(2 * n * t ^ 2 / (b - a) ^ 2)) := by
  simpa using measureReal_uStatistic_sub_ge_le μ hh hab ht

-- Test section: degree two on a sample of size five.
example (μ : Measure α) [IsProbabilityMeasure μ] {h : (Fin 2 → α) → ℝ} (hh : Measurable h)
    {a b : ℝ} (hab : ∀ y, h y ∈ Set.Icc a b) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin 5 => μ).real
        {x | t ≤ uStatistic h x - ∫ y, h y ∂(Measure.pi fun _ => μ)} ≤
      exp (-(4 * t ^ 2 / (b - a) ^ 2)) := by
  have := measureReal_uStatistic_sub_ge_le (n := 5) μ hh hab ht
  convert this using 4
  norm_num

-- Test section: a kernel with values in `[-1, 1]`.
example {n : ℕ} (μ : Measure α) [IsProbabilityMeasure μ] {h : (Fin 2 → α) → ℝ}
    (hh : Measurable h) (hab : ∀ y, h y ∈ Set.Icc (-1) 1) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => μ).real
        {x | t ≤ uStatistic h x - ∫ y, h y ∂(Measure.pi fun _ => μ)} ≤
      exp (-((n / 2 : ℕ) * t ^ 2 / 2)) := by
  have := measureReal_uStatistic_sub_ge_le (n := n) μ hh hab ht
  convert this using 3
  ring

-- Test section: the indicator of a measurable set of `m`-tuples.
example {m n : ℕ} (μ : Measure α) [IsProbabilityMeasure μ]
    {S : Set (Fin m → α)} (hS : MeasurableSet S) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => μ).real
        {x | t ≤ uStatistic (S.indicator 1) x - (Measure.pi fun _ : Fin m => μ).real S} ≤
      exp (-(2 * (n / m : ℕ) * t ^ 2)) := by
  have hab : ∀ y, S.indicator (1 : (Fin m → α) → ℝ) y ∈ Set.Icc 0 1 := fun y => by
    by_cases hy : y ∈ S <;> simp [hy]
  have := measureReal_uStatistic_sub_ge_le (n := n) μ (measurable_one.indicator hS) hab ht
  rw [integral_indicator_one hS] at this
  simpa using this

-- Test section: degree three on a sample of size two. The theorem applies, and its bound is `1`.
example (μ : Measure α) [IsProbabilityMeasure μ] {h : (Fin 3 → α) → ℝ} (hh : Measurable h)
    {a b : ℝ} (hab : ∀ y, h y ∈ Set.Icc a b) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin 2 => μ).real
        {x | t ≤ uStatistic h x - ∫ y, h y ∂(Measure.pi fun _ => μ)} ≤
      exp (-(2 * (2 / 3 : ℕ) * t ^ 2 / (b - a) ^ 2)) ∧
    exp (-(2 * (2 / 3 : ℕ) * t ^ 2 / (b - a) ^ 2)) = 1 :=
  ⟨measureReal_uStatistic_sub_ge_le μ hh hab ht, by simp⟩

end MathlibExtTest.Probability.Statistics.UStatisticHoeffding
