/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Martingale.OptionalStopping

/-!
# Exponential submartingales of sums of independent variables

* `ProbabilityTheory.submartingale_exp_mul_sum_of_iIndepFun`: for independent real random
  variables `W j` with `∫ exp (t W j) ≥ 1`, and such that every `exp (t ∑_{j ≤ i} W j)` is
  integrable, the process `i ↦ exp (t ∑_{j ≤ i} W j)` is a submartingale for the natural filtration
  of `W`.
* `MeasureTheory.Submartingale.measure_le_sup'_le`: Doob's maximal inequality for a nonnegative
  submartingale `M` (`maximal_ineq`) in the form `μ {ε ≤ max_{k ≤ n} M_k} ≤ B / ε`, where
  `∫ M_n ≤ B` and `ε ≠ 0`.

Together they give maximal exponential (Chernoff and Hoeffding type) bounds for partial sums of
independent random variables.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

/- For independent strongly measurable real random variables `W j` under a measure `μ` (their
independence makes `μ` a probability measure), if `1 ≤ ∫ exp (t * W j)` for every `j` and every
`exp (t * ∑_{j ≤ i} W j)` is integrable, then `i ↦ exp (t * ∑_{j ≤ i} W j)` is a submartingale
for the natural filtration of `W`. The lower bound holds, for instance, when `W j` is integrable
with mean `0` and `exp (t * W j)` is integrable, since `1 + x ≤ exp x`. -/
theorem submartingale_exp_mul_sum_of_iIndepFun
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : ℕ → Ω → ℝ} (hWsm : ∀ j, StronglyMeasurable (W j))
    (hWindep : iIndepFun W μ) {t : ℝ}
    (hint : ∀ i, Integrable (fun ω ↦ Real.exp (t * ∑ j ∈ Finset.range (i + 1), W j ω)) μ)
    (hlower : ∀ j, 1 ≤ ∫ ω, Real.exp (t * W j ω) ∂μ) :
    Submartingale
      (fun i ω ↦ Real.exp (t * ∑ j ∈ Finset.range (i + 1), W j ω))
      (Filtration.natural W hWsm) μ := by
  have : IsProbabilityMeasure μ := hWindep.isProbabilityMeasure
  let 𝒢 := Filtration.natural W hWsm
  let M := fun i ω ↦ Real.exp (t * ∑ j ∈ Finset.range (i + 1), W j ω)
  have hWadp : StronglyAdapted 𝒢 W := Filtration.stronglyAdapted_natural hWsm
  have hMsm : ∀ i, StronglyMeasurable[𝒢 i] (M i) := by
    intro i
    have hsum : StronglyMeasurable[𝒢 i]
        (fun ω ↦ ∑ j ∈ Finset.range (i + 1), W j ω) := by
      exact Finset.stronglyMeasurable_fun_sum (Finset.range (i + 1)) fun j hj ↦
        (hWadp j).mono (𝒢.mono (Nat.le_of_lt_succ (Finset.mem_range.1 hj)))
    exact Real.continuous_exp.comp_stronglyMeasurable (hsum.const_mul t)
  change Submartingale M 𝒢 μ
  apply submartingale_of_setIntegral_le_succ hMsm hint
  intro i s hs
  have hs0 : MeasurableSet s := 𝒢.le i s hs
  let P := M i
  let Q := fun ω ↦ Real.exp (t * W (i + 1) ω)
  let G := s.indicator P
  have hPsm : StronglyMeasurable[𝒢 i] P := hMsm i
  have hQmeas : Measurable Q :=
    Real.continuous_exp.measurable.comp (measurable_const.mul (hWsm (i + 1)).measurable)
  have hGsm : StronglyMeasurable[𝒢 i] G := hPsm.indicator hs
  have hGmeas : Measurable G := (hGsm.mono (𝒢.le i)).measurable
  have hQG : Q ⟂ᵢ[μ] G := by
    have hbase := hWindep.indep_comap_natural_of_lt hWsm (Nat.lt_succ_self i)
    apply indep_of_indep_of_le hbase
    · exact measurable_iff_comap_le.1 <|
        (Real.continuous_exp.measurable.comp (measurable_const.mul (comap_measurable _)))
    · exact measurable_iff_comap_le.1 hGsm.measurable
  have hfactor : ∫ ω, Q ω * G ω ∂μ = (∫ ω, Q ω ∂μ) * ∫ ω, G ω ∂μ :=
    hQG.integral_fun_mul_eq_mul_integral hQmeas.aestronglyMeasurable
      hGmeas.aestronglyMeasurable
  have hGnonneg : 0 ≤ ∫ ω, G ω ∂μ := by
    apply integral_nonneg
    intro ω
    exact Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _
  have hnext : s.indicator (M (i + 1)) = fun ω ↦ G ω * Q ω := by
    funext ω
    by_cases hω : ω ∈ s
    · simp only [G, Q, P, M, Set.indicator_of_mem hω, Finset.sum_range_succ]
      rw [← Real.exp_add]
      congr 1
      ring
    · simp [G, hω]
  calc
    ∫ ω in s, M i ω ∂μ = ∫ ω, G ω ∂μ := by
      simpa only [G, P] using (integral_indicator (μ := μ) hs0).symm
    _ = (∫ ω, G ω ∂μ) * 1 := by ring
    _ ≤ (∫ ω, G ω ∂μ) * ∫ ω, Q ω ∂μ :=
      mul_le_mul_of_nonneg_left (hlower (i + 1)) hGnonneg
    _ = ∫ ω, G ω * Q ω ∂μ := by
      rw [mul_comm, ← hfactor]
      apply integral_congr_ae
      filter_upwards with ω
      ring
    _ = ∫ ω, s.indicator (M (i + 1)) ω ∂μ := by rw [hnext]
    _ = ∫ ω in s, M (i + 1) ω ∂μ := integral_indicator hs0

end ProbabilityTheory

namespace MeasureTheory

/- Doob's maximal inequality (`maximal_ineq`) for a nonnegative submartingale `M` under a finite
measure, with a bound `B` on `∫ M n` and `ε ≠ 0`: the set where `max_{k ≤ n} M k` is at least
`ε` has measure at most `B / ε`. -/
theorem Submartingale.measure_le_sup'_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {𝒢 : Filtration ℕ ‹MeasurableSpace Ω›} {M : ℕ → Ω → ℝ}
    (hM : Submartingale M 𝒢 μ) (hMnonneg : 0 ≤ M) {ε : ℝ≥0} (hε : ε ≠ 0)
    (n : ℕ) {B : ℝ} (hB : ∫ ω, M n ω ∂μ ≤ B) :
    μ {ω | (ε : ℝ) ≤
        (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun k ↦ M k ω} ≤
      ENNReal.ofReal B / ε := by
  refine (ENNReal.le_div_iff_mul_le (Or.inl ?_) (Or.inl ?_)).2 ?_
  · exact_mod_cast hε
  · simp
  rw [mul_comm]
  refine (maximal_ineq hM hMnonneg n).trans ?_
  apply ENNReal.ofReal_le_ofReal
  exact (setIntegral_le_integral (hM.integrable n)
    (Filter.Eventually.of_forall fun ω ↦ hMnonneg n ω)).trans hB

end MeasureTheory
