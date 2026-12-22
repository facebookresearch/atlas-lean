/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CorrelatedSampling
import MathlibExt.Probability.Statistics.Bayesian.StochasticAcceptance

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal unitInterval

-- At the lower endpoint the single point u = 0 has zero mass.
example {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    ((μ.prod volume).restrict {p : X × I | p.2 ≤ 0}).fst = 0 := by
  simpa using Measure.fst_restrict_uniform_threshold μ (a := fun _ ↦ 0) measurable_const

-- With a deterministic simulator y = θ, the diagonal likelihood is one on every actual draw.
-- A loose envelope thins these draws but leaves the distribution of the parameter unchanged.
example (μ : Measure Bool) [IsProbabilityMeasure μ] :
    let P := (μ ⊗ₘ (Kernel.id : Kernel Bool Bool)).prod (volume : Measure I)
    let A := {z : (Bool × Bool) × I | (z.2 : ℝ) ≤ (if z.1.1 = z.1.2 then 1 else 0) / 2}
    (P[|A]).fst.fst = μ := by
  let L : Bool × Bool → ℝ≥0 := fun x ↦ if x.1 = x.2 then 1 else 0
  let κ : Kernel Bool Bool := Kernel.id
  have hL : Measurable L := Measurable.of_discrete
  have hq (θ : Bool) : (∫⁻ y, (L (θ, y) : ℝ≥0∞) ∂κ θ) = 1 := by
    rw [show κ θ = Measure.dirac θ from Kernel.id_apply θ, lintegral_dirac]
    simp [L]
  have hone : (∫⁻ _ : Bool, (1 : ℝ≥0∞) ∂μ) = 1 := by
    rw [lintegral_const, measure_univ, one_mul]
  have hZ : 0 < ∫⁻ θ, ∫⁻ y, (L (θ, y) : ℝ≥0∞) ∂κ θ ∂μ := by
    simpa only [hq, hone] using (zero_lt_one : (0 : ℝ≥0∞) < 1)
  have hbound (x : Bool × Bool) : L x ≤ 2 := by dsimp [L]; split <;> norm_num
  have h := (exact_noisy_abc μ κ L hL (c := 2) (by norm_num) hbound hZ).2
  simp only [hq, hone, inv_one, one_smul] at h
  simpa [L, apply_ite] using h

-- For a stochastic Boolean simulator, accepting matches weights θ by the probability that
-- its own simulator returns θ, not by its unconditional frequency in the simulated outputs.
example (μ : Measure Bool) [IsProbabilityMeasure μ] (κ : Kernel Bool Bool) [IsMarkovKernel κ]
    (he : 0 < ∫⁻ θ, κ θ {θ} ∂μ) :
    let P := (μ ⊗ₘ κ).prod (volume : Measure I)
    let A := {z : (Bool × Bool) × I | (z.2 : ℝ) ≤ if z.1.1 = z.1.2 then 1 else 0}
    (P[|A]).fst.fst = (∫⁻ θ, κ θ {θ} ∂μ)⁻¹ • μ.withDensity (fun θ ↦ κ θ {θ}) := by
  let L : Bool × Bool → ℝ≥0 := fun x ↦ if x.1 = x.2 then 1 else 0
  have hq (θ : Bool) : (∫⁻ y, (L (θ, y) : ℝ≥0∞) ∂κ θ) = κ θ {θ} := by
    calc
      _ = ∫⁻ y, ({θ} : Set Bool).indicator (fun _ ↦ (1 : ℝ≥0∞)) y ∂κ θ := by
        refine lintegral_congr fun y ↦ ?_
        by_cases h : y = θ
        · subst y
          simp [L]
        · simp [L, h, Ne.symm h]
      _ = _ := by rw [lintegral_indicator (measurableSet_singleton θ), setLIntegral_const, one_mul]
  have hbound (x : Bool × Bool) : L x ≤ 1 := by dsimp [L]; split <;> norm_num
  have hZ : 0 < ∫⁻ θ, ∫⁻ y, (L (θ, y) : ℝ≥0∞) ∂κ θ ∂μ := by simpa only [hq] using he
  have h := (exact_noisy_abc μ κ L Measurable.of_discrete (c := 1) zero_lt_one hbound hZ).2
  simp only [hq] at h
  simpa [L, apply_ite] using h

-- On an infinite stream of fresh trials, the loop terminates almost surely and its first
-- accepted parameter belongs to each measurable set S with the posterior probability of S.
open MathlibExt.Probability.CorrelatedSampling in
example {Θ Y : Type*} [MeasurableSpace Θ] [MeasurableSpace Y]
    (μ : Measure Θ) [IsProbabilityMeasure μ] (κ : Kernel Θ Y) [IsMarkovKernel κ]
    (L : Θ × Y → ℝ≥0) (hL : Measurable L) {c : ℝ≥0} (hc : 0 < c)
    (hbound : ∀ x, L x ≤ c) (hZ : 0 < ∫⁻ θ, ∫⁻ y, (L (θ, y) : ℝ≥0∞) ∂κ θ ∂μ)
    (S : Set Θ) (hS : MeasurableSet S) :
    let q := fun θ ↦ ∫⁻ y, (L (θ, y) : ℝ≥0∞) ∂κ θ
    let P := (μ ⊗ₘ κ).prod (volume : Measure I)
    let A := {z : (Θ × Y) × I | (z.2 : ℝ) ≤ (L z.1 : ℝ) / c}
    iidSeed P {z | firstHit A z = none} = 0 ∧
      iidSeed P {z | ∃ b ∈ A ∩ {x | x.1.1 ∈ S}, firstHit A z = some b} =
        ((∫⁻ θ, q θ ∂μ)⁻¹ • μ.withDensity q) S := by
  intro q P A
  have hA : MeasurableSet A := by
    unfold A
    exact measurableSet_le (by fun_prop) (by fun_prop)
  obtain ⟨hprob, hpost⟩ := exact_noisy_abc μ κ L hL hc hbound hZ
  have hpos : P A ≠ 0 := by
    intro h
    have hu : (P[|A]).fst.fst univ = 1 := hprob.measure_univ
    simp [cond_eq_zero_of_meas_eq_zero h] at hu
  refine ⟨iidSeed_noHit P hA hpos, ?_⟩
  refine (iidSeed_firstHit_mem P hA (hA.inter (measurable_fst (measurable_fst hS)))
    inter_subset_left).trans ?_
  rw [← hpost, Measure.fst_apply hS, Measure.fst_apply (measurable_fst hS),
    cond_apply hA, ENNReal.div_eq_inv_mul]
