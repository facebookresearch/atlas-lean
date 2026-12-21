/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.CopulaCensoringIdentifiability

open MeasureTheory ProbabilityTheory Set Filter Topology MathlibExt.Probability
open MathlibExt.Probability.Statistics.CountingProcess.ContinuousTime
open scoped ENNReal
open WantedExt.Biology.CopulaCensoringIdentifiabilityWanted

-- The endpoint condition permits a positive limit at the other endpoint.
example : EndpointMaxCondition (fun _ : ℝ => fun t : ℝ => t / (1 + t)) := by
  refine ⟨fun _ => 0, fun _ => 1, 0, 1, ?_, ?_, ?_, by norm_num⟩
  · intro p
    constructor
    · have hId : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have hDen : Tendsto (fun t : ℝ => 1 + t) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        simpa using (tendsto_const_nhds.add hId)
      simpa only [Pi.div_def, zero_div] using hId.div hDen one_ne_zero
    · have h : Tendsto (fun t : ℝ => 1 / (1 + t)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ 1 tendsto_id)
      have h' : Tendsto (fun t : ℝ => 1 - 1 / (1 + t)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds.sub h)
      refine h'.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      field_simp
      nlinarith
  · constructor
    · exact ⟨0, rfl⟩
    · rintro x ⟨p, rfl⟩
      exact le_rfl
  · constructor
    · exact ⟨0, rfl⟩
    · rintro x ⟨p, rfl⟩
      exact le_rfl

-- The other endpoint can instead supply the zero maximum.
example : EndpointMaxCondition (fun _ : ℝ => fun t : ℝ => 1 / (1 + t)) := by
  refine ⟨fun _ => 1, fun _ => 0, 1, 0, ?_, ?_, ?_, by norm_num⟩
  · intro p
    constructor
    · have hId : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have hDen : Tendsto (fun t : ℝ => 1 + t) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        simpa using (tendsto_const_nhds.add hId)
      have hOne : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
        tendsto_const_nhds
      simpa only [Pi.div_def, div_self one_ne_zero] using hOne.div hDen one_ne_zero
    · exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ 1 tendsto_id)
  · constructor
    · exact ⟨0, rfl⟩
    · rintro x ⟨p, rfl⟩
      exact le_rfl
  · constructor
    · exact ⟨0, rfl⟩
    · rintro x ⟨p, rfl⟩
      exact le_rfl

section Models

variable
    {Θ ΘT ΘC : Type*}
    (μT : ΘT → Measure ℝ) (μC : ΘC → Measure ℝ)
    (μ : Θ → ΘT → ΘC → Measure (ℝ × ℝ))
    [∀ θT, IsProbabilityMeasure (μT θT)]
    [∀ θC, IsProbabilityMeasure (μC θC)]
    [∀ θ θT θC, IsProbabilityMeasure (μ θ θT θC)]
    (fT : ΘT → ℝ → ℝ) (fC : ΘC → ℝ → ℝ)
    (𝒞 : Θ → ℝ → ℝ → ℝ)
    (hT_nonneg : ∀ θT t, 0 ≤ fT θT t)
    (hC_nonneg : ∀ θC t, 0 ≤ fC θC t)
    (hT_measurable : ∀ θT, Measurable (fT θT))
    (hC_measurable : ∀ θC, Measurable (fC θC))
    (hT_density : ∀ θT, μT θT = volume.withDensity (fun t => ENNReal.ofReal (fT θT t)))
    (hC_density : ∀ θC, μC θC = volume.withDensity (fun t => ENNReal.ofReal (fC θC t)))
    (hT_support : ∀ θT, μT θT (Iio 0) = 0)
    (hC_support : ∀ θC, μC θC (Iio 0) = 0)
    (hT_deriv : ∀ θT t, 0 < t → HasDerivAt (cdf (μT θT)) (fT θT t) t)
    (hC_deriv : ∀ θC t, 0 < t → HasDerivAt (cdf (μC θC)) (fC θC t) t)
    (h_margins : ∀ θ θT θC, (μ θ θT θC).fst = μT θT ∧ (μ θ θT θC).snd = μC θC)
    (h_joint_density : ∀ θ θT θC, μ θ θT θC ≪ volume)
    (h_copula : ∀ θ, IsCopula (𝒞 θ))
    (h_joint_cdf : ∀ θ θT θC t c,
      (μ θ θT θC).real (Iic t ×ˢ Iic c) = 𝒞 θ (cdf (μT θT) t) (cdf (μC θC) c))
    (h_diff_left : ∀ θ, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ (fun u' => 𝒞 θ u' v) u)
    (h_diff_right : ∀ θ, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ (fun v' => 𝒞 θ u v') v)
    (h_cont_left : ∀ θ,
      ContinuousOn (fun p : ℝ × ℝ => deriv (fun u => 𝒞 θ u p.2) p.1)
        (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (h_cont_right : ∀ θ,
      ContinuousOn (fun p : ℝ × ℝ => deriv (fun v => 𝒞 θ p.1 v) p.2)
        (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hC1T : ∀ θT₁ θT₂,
      (Tendsto (fun t => fT θT₁ t / fT θT₂ t) (𝓝[>] (0 : ℝ)) (𝓝 1) ↔ θT₁ = θT₂) ∧
      (Tendsto (fun t => fT θT₁ t / fT θT₂ t) atTop (𝓝 1) ↔ θT₁ = θT₂))
    (hC1C : ∀ θC₁ θC₂,
      (Tendsto (fun t => fC θC₁ t / fC θC₂ t) (𝓝[>] (0 : ℝ)) (𝓝 1) ↔ θC₁ = θC₂) ∧
      (Tendsto (fun t => fC θC₁ t / fC θC₂ t) atTop (𝓝 1) ↔ θC₁ = θC₂))
    (hC2a : EndpointMaxCondition (fun p : Θ × ΘT × ΘC => fun t =>
      deriv (fun v => 𝒞 p.1 (cdf (μT p.2.1) t) v) (cdf (μC p.2.2) t)))
    (hC2b : EndpointMaxCondition (fun p : Θ × ΘT × ΘC => fun t =>
      deriv (fun u => 𝒞 p.1 u (cdf (μC p.2.2) t)) (cdf (μT p.2.1) t)))
    (θ₁ θ₂ : Θ) (θT₁ θT₂ : ΘT) (θC₁ θC₂ : ΘC)
    (hobs : jointCensoredObsLaw (μ θ₁ θT₁ θC₁) = jointCensoredObsLaw (μ θ₂ θT₂ θC₂))


-- Marginal identification does not require injectivity of the copula parameterization.
example : θT₁ = θT₂ ∧ θC₁ = θC₂ := by
  have h := copula_dependent_censoring_identifiability μT μC μ fT fC 𝒞
    hT_nonneg hC_nonneg hT_measurable hC_measurable hT_density hC_density
    hT_support hC_support hT_deriv hC_deriv h_margins h_joint_density h_copula h_joint_cdf
    h_diff_left h_diff_right h_cont_left h_cont_right hC1T hC1C hC2a hC2b
    θ₁ θ₂ θT₁ θT₂ θC₁ θC₂ hobs
  exact ⟨h.1, h.2.1⟩

-- Copula-curve injectivity upgrades marginal identification to full parameter identification.
example
    (hinj : Function.Injective (fun θ => fun t : Ici (0 : ℝ) =>
      𝒞 θ (cdf (μT θT₁) t) (cdf (μC θC₁) t))) :
    (θ₁, θT₁, θC₁) = (θ₂, θT₂, θC₂) := by
  obtain ⟨hT, hC, hθ⟩ := copula_dependent_censoring_identifiability μT μC μ fT fC 𝒞
    hT_nonneg hC_nonneg hT_measurable hC_measurable hT_density hC_density
    hT_support hC_support hT_deriv hC_deriv h_margins h_joint_density h_copula h_joint_cdf
    h_diff_left h_diff_right h_cont_left h_cont_right hC1T hC1C hC2a hC2b
    θ₁ θ₂ θT₁ θT₂ θC₁ θC₂ hobs
  exact Prod.ext (hθ hinj) (Prod.ext hT hC)

end Models
