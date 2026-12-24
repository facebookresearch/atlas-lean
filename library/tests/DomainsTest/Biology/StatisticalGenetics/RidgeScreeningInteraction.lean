/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.RidgeScreeningInteraction

/-!
# Tests for ridge screening and interaction asymptotics
-/

open MeasureTheory ProbabilityTheory Matrix Filter
open MathlibExt.Probability.Statistics.LinearModel
open WantedExt.Biology.RidgeScreeningInteractionWanted

open scoped Topology

/-- With one biomarker, unit residual variances and orthonormal population designs,
the screening means are `-2 * r * δ` and the interaction limit has variance one.
The family includes zero and positive ridge penalties. -/
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T Y : Ω → ℝ) (X : Ω → Fin 1 → ℝ) (δ : Fin 2 → ℝ) (β : Fin 3 → ℝ)
    (hT : Measurable T) (hX : Measurable X) (hY : Measurable Y)
    (hT₂ : MemLp T 2 μ) (hX₂ : ∀ i, MemLp (X · i) 2 μ) (hY₂ : MemLp Y 2 μ)
    (hI : IndepFun T X μ) (hcenter : (∫ ω, T ω ∂μ) = 0 ∨ (∫ ω, X ω 0 ∂μ) = 0)
    (hβ : β 2 = 0)
    (hm : μ[fun ω => Y ω - screeningDesign T X ω ⬝ᵥ δ |
      MeasurableSpace.comap (screeningDesign T X) inferInstance] =ᵐ[μ] 0)
    (hv : μ[fun ω => (Y ω - screeningDesign T X ω ⬝ᵥ δ) ^ 2 |
      MeasurableSpace.comap (screeningDesign T X) inferInstance] =ᵐ[μ] fun _ => 1)
    (hm' : μ[fun ω => Y ω - interactionDesign T X 0 ω ⬝ᵥ β |
      MeasurableSpace.comap (interactionDesign T X 0) inferInstance] =ᵐ[μ] 0)
    (hv' : μ[fun ω => (Y ω - interactionDesign T X 0 ω ⬝ᵥ β) ^ 2 |
      MeasurableSpace.comap (interactionDesign T X 0) inferInstance] =ᵐ[μ] fun _ => 1)
    (hQ : popGram (screeningDesign T X) μ = 1)
    (hG : popGram (interactionDesign T X 0) μ = 1)
    (r : ℝ) (hr : 0 ≤ r) :
    let lam (n : ℕ) := r * Real.sqrt n
    let Z := screeningDesign T X
    let V := interactionDesign T X 0
    ∃ (γ : Measure (Fin 2 → ℝ)) (hγ : IsGaussian γ)
      (Γ : Measure ((Fin 2 → ℝ) × ℝ)) (hΓ : IsGaussian Γ),
      letI := hγ
      letI := hΓ
      (∀ k, (∫ z, z k ∂γ) = -2 * r * δ k) ∧
      (∀ k l, cov[fun z => z k, fun z => z l; γ] = (1 : Matrix (Fin 2) (Fin 2) ℝ) k l) ∧
      TendstoInDistribution (scaledError Z Y δ lam) atTop id
        (fun n => Measure.pi (fun _ : Fin n => μ)) γ ∧
      Γ.map Prod.fst = γ ∧ (∫ z, z.2 ∂Γ) = 0 ∧ cov[Prod.snd, Prod.snd; Γ] = 1 ∧
      cov[fun z => z.1 1, Prod.snd; Γ] = 0 ∧ IndepFun (fun z => z.1 1) Prod.snd Γ ∧
      TendstoInDistribution
        (fun (n : ℕ) (sample : Fin n → Ω) =>
          (scaledError Z Y δ lam n sample, scaledError V Y β (fun _ => 0) n sample 2))
        atTop id (fun n => Measure.pi (fun _ : Fin n => μ)) Γ := by
  intro lam Z V
  have hlam : Tendsto (fun n => lam n / Real.sqrt n) atTop (𝓝 r) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (mul_div_cancel_right₀ r (Real.sqrt_pos.2 (Nat.cast_pos.mpr hn)).ne').symm
  have hdetQ : (popGram Z μ).det ≠ 0 := by
    change (popGram (screeningDesign T X) μ).det ≠ 0
    rw [hQ, Matrix.det_one]
    exact one_ne_zero
  have hdetG : (popGram V μ).det ≠ 0 := by
    change (popGram (interactionDesign T X 0) μ).det ≠ 0
    rw [hG, Matrix.det_one]
    exact one_ne_zero
  obtain ⟨γ, hγ, hmean, hcov, hlim, hjoint⟩ :=
    tendstoInDistribution_ridgeScreening_interaction μ 1 T Y X δ 1 r lam hT hX hY hT₂ hX₂ hY₂
      zero_lt_one (fun _ => mul_nonneg hr (Real.sqrt_nonneg _)) hr hlam hm
      (by simpa only [one_pow] using hv) hdetQ
  have hJ := (hcenter.elim
    (fun hc => hjoint 0 β 1 zero_lt_one hI (Or.inl hc))
    (fun hc => hjoint 0 β 1 zero_lt_one hI (Or.inr hc)))
      hβ hm' (by simpa only [one_pow] using hv') hdetG
  obtain ⟨Γ, hΓ, hfst, hmean', hvar, hcross, hindep, hlim'⟩ := hJ
  refine ⟨γ, hγ, Γ, hΓ, ?_, ?_, hlim, hfst, hmean', ?_, hcross, hindep, hlim'⟩
  · simpa only [hQ, inv_one, one_mulVec] using hmean
  · simpa only [hQ, inv_one, one_pow, one_mul] using hcov
  · simpa only [hG, inv_one, one_pow, one_mul, Matrix.one_apply, ite_true] using hvar
