/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.CytotoxicPhenotypeEquilibriumTendstoOfIsSolution

/-! Tests for the long-time behaviour of the cytotoxic phenotype-structured model: drug-free
extinction under `γ² ≤ β η`, and the explicit limits for two concrete parameter sets, one without
drug and one under the dose `C = 3`. -/

open MeasureTheory Filter Topology
open Domains.Biology.CancerGenomics.CytotoxicPhenotypeEquilibrium
open WantedExt.Biology.CancerGenomics.CytotoxicPhenotypeEquilibriumWanted

namespace DomainsTest.Biology.CancerGenomics.CytotoxicPhenotypeEquilibriumTendstoOfIsSolution

/-- Without drug, the population goes extinct when `γ² ≤ β η`. -/
example {β γ η d : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hη : 0 < η) (hd : 0 < d) {n₀ : ℝ → ℝ}
    (h₀ : MemLp n₀ 1) (h₀' : MemLp n₀ ⊤) (h₀nn : ∀ᵐ x, 0 ≤ n₀ x) {Ω : Set ℝ}
    (hΩ : IsCompact Ω) (hΩpos : 0 < volume Ω) (h₀pos : ∀ᵐ x ∂volume.restrict Ω, 0 < n₀ x)
    {n : ℝ → ℝ → ℝ} (hn : IsSolution β γ η d 0 n₀ n) (hext : γ ^ 2 ≤ β * η) :
    Tendsto (fun t => totalNumber (fun x => n x t)) atTop (𝓝 0) :=
  (tendsto_of_isSolution hβ hγ hη hd le_rfl h₀ h₀' h₀nn hΩ hΩpos h₀pos hn).1
    (((drugFree β γ η d).2.2.2.2 hγ hβ.le hη.le).2 hext)

/-- For `β = η = d = 1`, `γ = 3` and no drug, `ρ → 2`, `μ → 0` and `σ² → 1`. -/
example {n₀ : ℝ → ℝ} (h₀ : MemLp n₀ 1) (h₀' : MemLp n₀ ⊤) (h₀nn : ∀ᵐ x, 0 ≤ n₀ x)
    {Ω : Set ℝ} (hΩ : IsCompact Ω) (hΩpos : 0 < volume Ω)
    (h₀pos : ∀ᵐ x ∂volume.restrict Ω, 0 < n₀ x) {n : ℝ → ℝ → ℝ}
    (hn : IsSolution 1 3 1 1 0 n₀ n) :
    Tendsto (fun t => totalNumber (fun x => n x t)) atTop (𝓝 2) ∧
      Tendsto (fun t => meanPhenotype (fun x => n x t)) atTop (𝓝 0) ∧
      Tendsto (fun t => phenotypeVariance (fun x => n x t)) atTop (𝓝 1) := by
  have h := (tendsto_of_isSolution (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    le_rfl h₀ h₀' h₀nn hΩ hΩpos h₀pos hn).2
    (by norm_num [effectiveGradient, effectiveMaxFitness])
  have e₁ : equilibriumSize 1 3 1 1 0 = 2 := by
    norm_num [equilibriumSize, effectiveMaxFitness, effectiveGradient]
  have e₂ : selectedPhenotype 1 0 = 0 := by norm_num [selectedPhenotype]
  have e₃ : equilibriumVariance 1 1 0 = 1 := by norm_num [equilibriumVariance, effectiveGradient]
  rwa [e₁, e₂, e₃] at h

/-- For `β = η = d = 1`, `γ = 4` and the dose `C = 3`, `γ_C = 13 / 4 > 2 = (β η_C)^{1/2}`, so
`ρ → 5 / 4`, `μ → 3 / 4` and `σ² → 1 / 2`. -/
example {n₀ : ℝ → ℝ} (h₀ : MemLp n₀ 1) (h₀' : MemLp n₀ ⊤) (h₀nn : ∀ᵐ x, 0 ≤ n₀ x)
    {Ω : Set ℝ} (hΩ : IsCompact Ω) (hΩpos : 0 < volume Ω)
    (h₀pos : ∀ᵐ x ∂volume.restrict Ω, 0 < n₀ x) {n : ℝ → ℝ → ℝ}
    (hn : IsSolution 1 4 1 1 3 n₀ n) :
    Tendsto (fun t => totalNumber (fun x => n x t)) atTop (𝓝 (5 / 4)) ∧
      Tendsto (fun t => meanPhenotype (fun x => n x t)) atTop (𝓝 (3 / 4)) ∧
      Tendsto (fun t => phenotypeVariance (fun x => n x t)) atTop (𝓝 (1 / 2)) := by
  have hs : √(1 * effectiveGradient 1 3) = 2 := by
    rw [effectiveGradient, show (1 : ℝ) * (1 + 3) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have h := (tendsto_of_isSolution (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) h₀ h₀' h₀nn hΩ hΩpos h₀pos hn).2
    (by rw [hs]; norm_num [effectiveMaxFitness])
  have e₁ : equilibriumSize 1 4 1 1 3 = 5 / 4 := by
    rw [equilibriumSize, hs]
    norm_num [effectiveMaxFitness]
  have e₂ : selectedPhenotype 1 3 = 3 / 4 := by norm_num [selectedPhenotype]
  have e₃ : equilibriumVariance 1 1 3 = 1 / 2 := by
    rw [equilibriumVariance, effectiveGradient, show (1 : ℝ) / (1 + 3) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rwa [e₁, e₂, e₃] at h

/-- Under the dose `C = 3` with `β = η = d = γ = 1`, `γ_C = 1 / 4 ≤ 2 = (β η_C)^{1/2}` and the
population goes extinct. -/
example {n₀ : ℝ → ℝ} (h₀ : MemLp n₀ 1) (h₀' : MemLp n₀ ⊤) (h₀nn : ∀ᵐ x, 0 ≤ n₀ x)
    {Ω : Set ℝ} (hΩ : IsCompact Ω) (hΩpos : 0 < volume Ω)
    (h₀pos : ∀ᵐ x ∂volume.restrict Ω, 0 < n₀ x) {n : ℝ → ℝ → ℝ}
    (hn : IsSolution 1 1 1 1 3 n₀ n) :
    Tendsto (fun t => totalNumber (fun x => n x t)) atTop (𝓝 0) := by
  have hs : √(1 * effectiveGradient 1 3) = 2 := by
    rw [effectiveGradient, show (1 : ℝ) * (1 + 3) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  exact (tendsto_of_isSolution (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) h₀ h₀' h₀nn hΩ hΩpos h₀pos hn).1
    (by rw [hs]; norm_num [effectiveMaxFitness])

end DomainsTest.Biology.CancerGenomics.CytotoxicPhenotypeEquilibriumTendstoOfIsSolution
