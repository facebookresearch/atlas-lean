/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Function.VanishingIntegralTests

open Set MeasureTheory Filter
open scoped Topology ENNReal

-- A witness passes even the test supported on the integer 0, but fails global convergence.
example : ∃ f : ℕ → ℕ → ℝ,
    Tendsto (fun n ↦ f n 0) atTop (𝓝 0) ∧ ¬TendstoInMeasure Measure.count f atTop 0 := by
  obtain ⟨f, _, h, hn⟩ := exists_vanishing_integral_tests_not_tendstoInMeasure
  let g := ({0} : Set ℕ).indicator (fun _ ↦ (1 : ℝ))
  have hg : Integrable g Measure.count := (integrable_indicator_iff (measurableSet_singleton _)).mpr
    (integrableOn_const (by simp))
  have he (n : ℕ) : (fun k ↦ f n k * g k) = ({0} : Set ℕ).indicator (f n) := by
    funext k
    by_cases hk : k ∈ ({0} : Set ℕ)
    · simp only [g, indicator_of_mem hk, mul_one]
    · simp only [g, indicator_of_notMem hk, mul_zero]
  have ht := (h g hg).2
  simp_rw [he, integral_indicator (measurableSet_singleton _)] at ht
  exact ⟨f, by simpa using ht, hn⟩

-- The same product tests for a nonnegative sequence do control every finite counting window.
example (f : ℕ → ℕ → ℝ) (hn : ∀ n k, 0 ≤ f n k)
    (h : ∀ g : ℕ → ℝ, Integrable g Measure.count →
      (∀ n, Integrable (fun k ↦ f n k * g k) Measure.count) ∧
      Tendsto (fun n ↦ ∫ k, f n k * g k ∂Measure.count) atTop (𝓝 0)) (s : Finset ℕ) :
    TendstoInMeasure (Measure.count.restrict (s : Set ℕ)) f atTop 0 :=
  tendstoInMeasure_restrict_of_nonneg_integral_tests (fun n ↦ Eventually.of_forall (hn n)) h
    s.finite_toSet.measurableSet (Measure.count_apply_lt_top.mpr s.finite_toSet).ne

-- When the whole measure is finite, the local conclusion applies globally, including for μ = 0.
example {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (f : ℕ → X → ℝ) (hn : ∀ n, 0 ≤ᵐ[μ] f n)
    (h : ∀ g : X → ℝ, Integrable g μ → (∀ n, Integrable (fun x ↦ f n x * g x) μ) ∧
      Tendsto (fun n ↦ ∫ x, f n x * g x ∂μ) atTop (𝓝 0)) : TendstoInMeasure μ f atTop 0 := by
  simpa using tendstoInMeasure_restrict_of_nonneg_integral_tests hn h MeasurableSet.univ
    (measure_ne_top μ univ)
