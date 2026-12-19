/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biochemistry.PCRThresholdCycle

/-! # Boundary tests for rounded and exact PCR threshold cycles -/

namespace DomainsTest.Biology.Biochemistry.PCRThresholdCycle

open MeasureTheory Filter Topology
open Domains.Biology.Biochemistry.PCRObservabilityThreshold
open MathlibExt.Probability.SizeDependentSplitting

private lemma process_zero_start {Ω : Type*} (p : ℕ → ℝ)
    (U : ℕ → ℕ → Ω → ℝ) (ω : Ω) (n : ℕ) : process p U 0 n ω = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [process, ih, successes]

example {Ω : Type*} (v K : ℝ) (hv : 0 ≤ v) (U : ℕ → ℕ → Ω → ℝ) (ω : Ω) :
    density v K U 0 ⌊Real.logb (1 + v) K⌋₊ ω -
      limitFunction v (linearLimit v U 0 ω *
        (1 + v) ^ ((⌊Real.logb (1 + v) K⌋₊ : ℝ) - Real.logb (1 + v) K)) = 0 := by
  have hW : linearLimit v U 0 ω = 0 := by
    unfold linearLimit
    simp only [process_zero_start, Nat.cast_zero, zero_div]
    exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).limUnder_eq
  simp only [density, moleculeCount, process_zero_start, Nat.cast_zero, zero_div, hW,
    zero_mul, limitFunction_zero hv, sub_zero]

example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : ℕ → ℕ → Ω → ℝ} (hU : IsUniformArray U μ) (z₀ : ℕ) :
    TendstoInMeasure μ (fun K : ℝ => fun ω =>
      density 1 K U z₀ ⌊Real.logb 2 K⌋₊ ω -
        limitFunction 1 (linearLimit 1 U z₀ ω *
          (2 : ℝ) ^ ((⌊Real.logb 2 K⌋₊ : ℝ) - Real.logb 2 K))) atTop (fun _ => 0) := by
  simpa only [one_add_one_eq_two] using
    tendstoInMeasure_density_floor_logb (v := 1) hU zero_lt_one le_rfl z₀

open WantedExt.Biology.Biochemistry.PCRObservabilityThresholdWanted

-- At full replication efficiency the limiting test-function value is deterministic.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : ℕ → ℕ → Ω → ℝ} (hU : IsUniformArray U μ) (z₀ : ℕ)
    (g : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun m : ℕ => ∫ ω, g (density 1 (2 ^ m) U z₀ m ω) ∂μ) atTop
      (𝓝 (g (limitFunction 1 z₀))) := by
  have heq : (∫ ω, g (limitFunction 1 (linearLimit 1 U z₀ ω)) ∂μ) = g (limitFunction 1 z₀) := by
    calc
      _ = ∫ _ω, g (limitFunction 1 z₀) ∂μ := by
        apply integral_congr_ae
        filter_upwards [linearLimit_ae_eq_of_one hU z₀] with ω hω
        rw [hω]
      _ = _ := by simp
  simpa only [one_add_one_eq_two, heq] using
    tendsto_integral_density_logb (v := 1) hU zero_lt_one le_rfl z₀ g

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {U : ℕ → ℕ → Ω → ℝ}

-- A joint observable spanning both sides of the threshold, including truncation at cycle zero.
example (hU : IsUniformArray U μ) {v : ℝ} (hv : 0 < v) (hv1 : v ≤ 1) (z₀ : ℕ)
    (g : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun m : ℕ => ∫ ω, g (density v ((1 + v) ^ m) U z₀ (m + 1) ω -
        density v ((1 + v) ^ m) U z₀ (m - 1) ω) ∂μ) atTop
      (𝓝 (∫ ω, g (limitFunction v ((1 + v) * linearLimit v U z₀ ω) -
        limitFunction v ((1 + v)⁻¹ * linearLimit v U z₀ ω)) ∂μ)) := by
  let Δ : ContinuousMap (ℤ → ℝ) ℝ :=
    ⟨fun x => x 1 - x (-1), (continuous_apply 1).sub (continuous_apply (-1))⟩
  have hs (m : ℕ) : ((m : ℤ) + 1).toNat = m + 1 := by omega
  have hp (m : ℕ) : ((m : ℤ) + -1).toNat = m - 1 := by omega
  simpa only [BoundedContinuousFunction.compContinuous_apply, Δ, ContinuousMap.coe_mk,
    hs, hp, zpow_one, zpow_neg_one] using
    tendsto_integral_density_sequence hU hv hv1 z₀ (g.compContinuous Δ)

-- At full replication efficiency the limiting trajectory is deterministic.
example (hU : IsUniformArray U μ) (z₀ : ℕ) (G : BoundedContinuousFunction (ℤ → ℝ) ℝ) :
    Tendsto (fun m : ℕ => ∫ ω, G (fun k : ℤ =>
      density 1 (2 ^ m) U z₀ ((m : ℤ) + k).toNat ω) ∂μ) atTop
      (𝓝 (G (fun k : ℤ => limitFunction 1 ((2 : ℝ) ^ k * z₀)))) := by
  have h := tendsto_integral_density_sequence (v := 1) hU zero_lt_one le_rfl z₀ G
  rw [one_add_one_eq_two] at h
  have he : (fun ω => G (fun k : ℤ => limitFunction 1 ((2 : ℝ) ^ k * linearLimit 1 U z₀ ω)))
      =ᵐ[μ] fun _ => G (fun k : ℤ => limitFunction 1 ((2 : ℝ) ^ k * z₀)) := by
    filter_upwards [linearLimit_ae_eq_of_one hU z₀] with ω hω
    rw [hω]
  rwa [integral_congr_ae he, integral_const, probReal_univ, one_smul] at h

end DomainsTest.Biology.Biochemistry.PCRThresholdCycle
