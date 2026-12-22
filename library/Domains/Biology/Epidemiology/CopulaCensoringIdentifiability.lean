/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Statistics.Survival.CopulaCensoring
import MathlibExt.Probability.CdfContinuityPoints
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Identifiability of parametric copula models for dependent censoring

This module proves `copula_dependent_censoring_identifiability`.
-/

@[expose] public section

namespace WantedExt.Biology.CopulaCensoringIdentifiabilityWanted

open MeasureTheory ProbabilityTheory Set Filter Topology MathlibExt.Probability
open MathlibExt.Probability.Statistics.CountingProcess.ContinuousTime
open scoped ENNReal

/-- For a family of functions `h p : ℝ → ℝ` indexed by `p : P`: for every `p`, `h p t` has a finite
limit `l₀ p` as `t → 0` from the right and a finite limit `lTop p` as `t → ∞`; the values `l₀ p`
over all `p` have a greatest element `m₀`, the values `lTop p` have a greatest element `mTop`,
and `min m₀ mTop = 0`. The parameter type can be a product of spaces. -/
def EndpointMaxCondition {P : Type*} (h : P → ℝ → ℝ) : Prop :=
  ∃ l₀ lTop : P → ℝ, ∃ m₀ mTop : ℝ,
    (∀ p, Tendsto (h p) (𝓝[>] (0 : ℝ)) (𝓝 (l₀ p)) ∧
      Tendsto (h p) atTop (𝓝 (lTop p))) ∧
    IsGreatest (range l₀) m₀ ∧ IsGreatest (range lTop) mTop ∧ min m₀ mTop = 0

section Helpers

private lemma eventually_density_ne_zero {L : Filter ℝ} {f : ℝ → ℝ}
    (h : Tendsto (fun t => f t / f t) L (𝓝 1)) : ∀ᶠ t in L, f t ≠ 0 := by
  filter_upwards [h.eventually (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht
  intro hz
  simp [hz] at ht

private lemma cdf_interior_of_deriv {m : Measure ℝ} [IsProbabilityMeasure m]
    {t d : ℝ} (hd : HasDerivAt (cdf m) d t) (hne : d ≠ 0) :
    cdf m t ∈ Ioo (0 : ℝ) 1 := by
  constructor
  · by_contra h
    have hz : cdf m t = 0 := le_antisymm (not_lt.1 h) (cdf_nonneg m t)
    have hm : IsLocalMin (cdf m) t := Eventually.of_forall fun x => by
      rw [hz]
      exact cdf_nonneg m x
    exact hne (hm.hasDerivAt_eq_zero hd)
  · by_contra h
    have hz : cdf m t = 1 := le_antisymm (cdf_le_one m t) (not_lt.1 h)
    have hm : IsLocalMax (cdf m) t := Eventually.of_forall fun x => by
      rw [hz]
      exact cdf_le_one m x
    exact hne (hm.hasDerivAt_eq_zero hd)

private lemma copula_deriv_left_nonneg {C : ℝ → ℝ → ℝ} (hC : IsCopula C)
    {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    0 ≤ deriv (fun x => C x v) u := by
  have hm : MonotoneOn (fun x => C x v) (Icc (0 : ℝ) 1) :=
    fun x hx y hy hxy => hC.mono_left hx.1 hxy hy.2 hv
  have h := hm.derivWithin_nonneg (x := u)
  rwa [derivWithin_of_mem_nhds (Icc_mem_nhds hu.1 hu.2)] at h

private lemma endpoint_zero {P : Type*} {h : P → ℝ → ℝ}
    (hc : EndpointMaxCondition h)
    (h₀ : ∀ p, ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ h p t)
    (hTop : ∀ p, ∀ᶠ t in atTop, 0 ≤ h p t) :
    (∀ p, Tendsto (h p) (𝓝[>] (0 : ℝ)) (𝓝 0)) ∨
      (∀ p, Tendsto (h p) atTop (𝓝 0)) := by
  obtain ⟨l₀, lTop, m₀, mTop, hl, hm₀, hmTop, hmin⟩ := hc
  have hp₀ (p : P) : 0 ≤ l₀ p := ge_of_tendsto (hl p).1 (h₀ p)
  have hpTop (p : P) : 0 ≤ lTop p := ge_of_tendsto (hl p).2 (hTop p)
  rcases min_cases m₀ mTop with ⟨hm, _⟩ | ⟨hm, _⟩
  · left
    have hz : m₀ = 0 := hm.symm.trans hmin
    intro p
    have he : l₀ p = 0 := le_antisymm (hz ▸ hm₀.2 ⟨p, rfl⟩) (hp₀ p)
    simpa only [he] using (hl p).1
  · right
    have hz : mTop = 0 := hm.symm.trans hmin
    intro p
    have he : lTop p = 0 := le_antisymm (hz ▸ hmTop.2 ⟨p, rfl⟩) (hpTop p)
    simpa only [he] using (hl p).2

private lemma cdf_zero_of_support {m : Measure ℝ} [IsProbabilityMeasure m]
    {f : ℝ → ℝ} (hm : m = volume.withDensity (fun t => ENNReal.ofReal (f t)))
    (hsupport : m (Iio 0) = 0) : cdf m 0 = 0 := by
  have hs : m {0} = 0 := by
    rw [hm]
    exact withDensity_absolutelyContinuous _ _ Real.volume_singleton
  have hz : m (Iic 0) = 0 := by
    rw [← Iio_union_right]
    exact measure_union_null hsupport hs
  rw [cdf_eq_real, measureReal_def, hz, ENNReal.toReal_zero]

private lemma real_Ioc_eq_cdf_sub (m : Measure ℝ) [IsProbabilityMeasure m]
    {x y : ℝ} (hxy : x ≤ y) : m.real (Ioc x y) = cdf m y - cdf m x := by
  rw [measureReal_def, CdfContinuityPoints.measure_Ioc_eq_ofReal_cdf m x y,
    ENNReal.toReal_ofReal (sub_nonneg.2 (monotone_cdf m hxy))]

private lemma derivative_mass_bound (m₁ m₂ : Measure ℝ)
    [IsProbabilityMeasure m₁] [IsProbabilityMeasure m₂] {f₁ f₂ : ℝ → ℝ}
    {a b t : ℝ} {S : Set ℝ} (hS : S ∈ 𝓝 t)
    (h₁ : HasDerivAt (cdf m₁) (f₁ t) t) (h₂ : HasDerivAt (cdf m₂) (f₂ t) t)
    (hbound : ∀ B, MeasurableSet B → B ⊆ S → a * m₁.real B ≤ b * m₂.real B) :
    a * f₁ t ≤ b * f₂ t := by
  obtain ⟨l, u, ht, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 hS
  have hm : MonotoneOn (fun x => b * cdf m₂ x - a * cdf m₁ x) (Ioo l u) := by
    intro x hx y hy hxy
    have hb := hbound (Ioc x y) measurableSet_Ioc (fun z hz =>
      hsub ⟨hx.1.trans hz.1, hz.2.trans_lt hy.2⟩)
    rw [real_Ioc_eq_cdf_sub m₁ hxy, real_Ioc_eq_cdf_sub m₂ hxy] at hb
    linarith
  have hd : HasDerivAt (fun x => b * cdf m₂ x - a * cdf m₁ x)
      (b * f₂ t - a * f₁ t) t := (h₂.const_mul b).sub (h₁.const_mul a)
  have hn := hm.derivWithin_nonneg (x := t)
  rw [derivWithin_of_mem_nhds (Ioo_mem_nhds ht.1 ht.2), hd.deriv] at hn
  linarith

private lemma density_const_mass (m : Measure ℝ) {f : ℝ → ℝ}
    (hm : m = volume.withDensity (fun t => ENNReal.ofReal (f t)))
    (hf : ∀ t, 0 ≤ f t) {B : Set ℝ} (hB : MeasurableSet B) (c : ℝ) :
    (∫⁻ t in B, ENNReal.ofReal (c * f t)) = ENNReal.ofReal c * m B := by
  simp_rw [ENNReal.ofReal_mul' (hf _)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hm, withDensity_apply _ hB]

private lemma observed_mass_comparison (m₁ m₂ : Measure ℝ)
    [IsProbabilityMeasure m₁] [IsProbabilityMeasure m₂] {f₁ f₂ h₁ h₂ : ℝ → ℝ}
    (hm₁ : m₁ = volume.withDensity (fun t => ENNReal.ofReal (f₁ t)))
    (hm₂ : m₂ = volume.withDensity (fun t => ENNReal.ofReal (f₂ t)))
    (hf₁ : ∀ t, 0 ≤ f₁ t) (hf₂ : ∀ t, 0 ≤ f₂ t) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) {B : Set ℝ} (hB : MeasurableSet B)
    (hlo : ∀ t ∈ B, a ≤ 1 - h₁ t) (hhi : ∀ t ∈ B, 1 - h₂ t ≤ b)
    (heq : (∫⁻ t in B, ENNReal.ofReal ((1 - h₁ t) * f₁ t)) =
      ∫⁻ t in B, ENNReal.ofReal ((1 - h₂ t) * f₂ t)) :
    a * m₁.real B ≤ b * m₂.real B := by
  have hl : ENNReal.ofReal a * m₁ B ≤ ∫⁻ t in B, ENNReal.ofReal ((1 - h₁ t) * f₁ t) := by
    rw [← density_const_mass m₁ hm₁ hf₁ hB a]
    exact setLIntegral_mono' hB fun t ht => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (hlo t ht) (hf₁ t))
  have hu : (∫⁻ t in B, ENNReal.ofReal ((1 - h₂ t) * f₂ t)) ≤ ENNReal.ofReal b * m₂ B := by
    rw [← density_const_mass m₂ hm₂ hf₂ hB b]
    exact setLIntegral_mono' hB fun t ht => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (hhi t ht) (hf₂ t))
  have h : ENNReal.ofReal a * m₁ B ≤ ENNReal.ofReal b * m₂ B :=
    hl.trans (heq.symm ▸ hu)
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (measure_ne_top m₂ B)) h
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb,
    measureReal_def] using hr

private lemma local_atTop {p : ℝ → Prop} (h : ∀ᶠ t in atTop, p t) :
    ∀ᶠ t in atTop, ∀ᶠ x in 𝓝 t, p x := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 h
  filter_upwards [eventually_gt_atTop a] with t ht
  filter_upwards [eventually_gt_nhds ht] with x hx
  exact ha x hx.le

private lemma local_zero {p : ℝ → Prop} (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), p t) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ x in 𝓝 t, p x :=
  (eventually_nhdsWithin_eventually_nhds_iff_of_isOpen isOpen_Ioi).2 h

private lemma ratio_limit (m₁ m₂ : Measure ℝ)
    [IsProbabilityMeasure m₁] [IsProbabilityMeasure m₂] {f₁ f₂ h₁ h₂ : ℝ → ℝ}
    (hm₁ : m₁ = volume.withDensity (fun t => ENNReal.ofReal (f₁ t)))
    (hm₂ : m₂ = volume.withDensity (fun t => ENNReal.ofReal (f₂ t)))
    (hf₁ : ∀ t, 0 ≤ f₁ t) (hf₂ : ∀ t, 0 ≤ f₂ t)
    (hd₁ : ∀ t, 0 < t → HasDerivAt (cdf m₁) (f₁ t) t)
    (hd₂ : ∀ t, 0 < t → HasDerivAt (cdf m₂) (f₂ t) t)
    (heq : ∀ B, MeasurableSet B →
      (∫⁻ t in B, ENNReal.ofReal ((1 - h₁ t) * f₁ t)) =
        ∫⁻ t in B, ENNReal.ofReal ((1 - h₂ t) * f₂ t))
    {L : Filter ℝ} (hpos : ∀ᶠ t in L, 0 < t)
    (hlocal : ∀ p : ℝ → Prop, (∀ᶠ t in L, p t) → ∀ᶠ t in L, ∀ᶠ x in 𝓝 t, p x)
    (hne : ∀ᶠ t in L, f₂ t ≠ 0)
    (hh₁ : Tendsto h₁ L (𝓝 0)) (hh₂ : Tendsto h₂ L (𝓝 0)) :
    Tendsto (fun t => f₁ t / f₂ t) L (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := min (1 / 2) (ε / 16)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδhalf : δ ≤ 1 / 2 := min_le_left _ _
  have hδε : δ ≤ ε / 16 := min_le_right _ _
  have hb : ∀ᶠ t in L, h₁ t ∈ Ioo (-δ) δ ∧ h₂ t ∈ Ioo (-δ) δ :=
    (hh₁.eventually (Ioo_mem_nhds (by linarith) hδ)).and
      (hh₂.eventually (Ioo_mem_nhds (by linarith) hδ))
  filter_upwards [hlocal _ hb, hpos, hne] with t ht hpt hnt
  let S : Set ℝ := {x | h₁ x ∈ Ioo (-δ) δ ∧ h₂ x ∈ Ioo (-δ) δ}
  have hS : S ∈ 𝓝 t := ht
  have ha : 0 ≤ 1 - δ := by linarith
  have hb' : 0 ≤ 1 + δ := by linarith
  have h12 : (1 - δ) * f₁ t ≤ (1 + δ) * f₂ t := by
    apply derivative_mass_bound m₁ m₂ hS (hd₁ t hpt) (hd₂ t hpt)
    intro B hB hBS
    exact observed_mass_comparison m₁ m₂ hm₁ hm₂ hf₁ hf₂ ha hb' hB
      (fun x hx => by have := (hBS hx).1.2; linarith)
      (fun x hx => by have := (hBS hx).2.1; linarith) (heq B hB)
  have h21 : (1 - δ) * f₂ t ≤ (1 + δ) * f₁ t := by
    apply derivative_mass_bound m₂ m₁ hS (hd₂ t hpt) (hd₁ t hpt)
    intro B hB hBS
    exact observed_mass_comparison m₂ m₁ hm₂ hm₁ hf₂ hf₁ ha hb' hB
      (fun x hx => by have := (hBS hx).2.2; linarith)
      (fun x hx => by have := (hBS hx).1.1; linarith) (heq B hB).symm
  have hp : 0 < f₂ t := lt_of_le_of_ne (hf₂ t) (Ne.symm hnt)
  have hd12 := (div_le_div_iff_of_pos_right hp).2 h12
  have hd21 := (div_le_div_iff_of_pos_right hp).2 h21
  simp only [mul_div_assoc, div_self hnt, mul_one] at hd12 hd21
  have hr : 0 ≤ f₁ t / f₂ t := div_nonneg (hf₁ t) (hf₂ t)
  have hδr := mul_le_mul_of_nonneg_right hδhalf hr
  have hr3 : f₁ t / f₂ t ≤ 3 := by nlinarith
  have hδr3 := mul_le_mul_of_nonneg_left hr3 hδ.le
  rw [Real.dist_eq, abs_lt]
  constructor <;> nlinarith

end Helpers

/-- **Identifiability under copula-dependent censoring.** In the joint-density setting of
`copula_dependent_censoring_observed_density`, let the two marginal laws and the copula
belong to parametric families. Assume (C1): at each of zero and infinity, the ratio of
two marginal densities tends to one if and only if their marginal parameters agree,
for both margins. Assume (C2a) and (C2b): for each conditional copula distribution,
the minimum of the two endpoint maxima of its limits over all parameter triples is zero.
Then the law of `(Y, Δ) = (min(T, C), 1{T ≤ C})`, equivalently its density up to equality
almost everywhere, identifies both marginal parameters. It also identifies the copula
parameter whenever the copula family restricted to the entire nonnegative-time
marginal-CDF curve is injectively parameterized, with the marginal parameters fixed.

Times are nonnegative, as in the source's Section 2, and the limit at zero is from the
right. The density hypotheses include their pointwise interpretation as derivatives
of the marginal CDFs on positive times, making explicit the differentiability used in
the source's density formulas and tail-ratio argument. This fixes density representatives
without requiring strict positivity everywhere. Joint absolute continuity and continuous
copula partial derivatives are the hypotheses of the observed-density prerequisite.
`EndpointMaxCondition` explicitly supplies the limits and attained maxima in (C2).
Copula-parameter injectivity is an additional hypothesis.
In (C1), a density ratio is taken to be zero wherever its denominator is zero.

Source: C. Czado and I. Van Keilegom, "Dependent censoring based on parametric copulas",
Biometrika 110 (2023), 721–738, https://doi.org/10.1093/biomet/asac067, Section 2,
Theorem 3.1 and its Appendix proof; also the open-access preprint arXiv:2104.06872.
The source states the copula-parameter conclusion without the injectivity hypothesis;
the source does not prove that clause in the form stated here. -/
public theorem copula_dependent_censoring_identifiability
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
    (hobs : jointCensoredObsLaw (μ θ₁ θT₁ θC₁) = jointCensoredObsLaw (μ θ₂ θT₂ θC₂)) :
    θT₁ = θT₂ ∧ θC₁ = θC₂ ∧
      (Function.Injective (fun θ => fun t : Ici (0 : ℝ) =>
        𝒞 θ (cdf (μT θT₁) t) (cdf (μC θC₁) t)) → θ₁ = θ₂)
    := by
  have hnT₀ (p : ΘT) := eventually_density_ne_zero ((hC1T p p).1.mpr rfl)
  have hnC₀ (p : ΘC) := eventually_density_ne_zero ((hC1C p p).1.mpr rfl)
  have hnTTop (p : ΘT) := eventually_density_ne_zero ((hC1T p p).2.mpr rfl)
  have hnCTop (p : ΘC) := eventually_density_ne_zero ((hC1C p p).2.mpr rfl)
  have hi₀ (p : Θ × ΘT × ΘC) : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      cdf (μT p.2.1) t ∈ Ioo (0 : ℝ) 1 ∧ cdf (μC p.2.2) t ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin, hnT₀ p.2.1, hnC₀ p.2.2] with t ht hT hC
    exact ⟨cdf_interior_of_deriv (hT_deriv _ t ht) hT,
      cdf_interior_of_deriv (hC_deriv _ t ht) hC⟩
  have hiTop (p : Θ × ΘT × ΘC) : ∀ᶠ t in atTop,
      cdf (μT p.2.1) t ∈ Ioo (0 : ℝ) 1 ∧ cdf (μC p.2.2) t ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hnTTop p.2.1, hnCTop p.2.2]
      with t ht hT hC
    exact ⟨cdf_interior_of_deriv (hT_deriv _ t ht) hT,
      cdf_interior_of_deriv (hC_deriv _ t ht) hC⟩
  have ha := endpoint_zero hC2a
    (fun p => (hi₀ p).mono fun t ht => copula_deriv_left_nonneg (h_copula p.1).swap
      ht.2 ⟨ht.1.1.le, ht.1.2.le⟩)
    (fun p => (hiTop p).mono fun t ht => copula_deriv_left_nonneg (h_copula p.1).swap
      ht.2 ⟨ht.1.1.le, ht.1.2.le⟩)
  have hb := endpoint_zero hC2b
    (fun p => (hi₀ p).mono fun t ht => copula_deriv_left_nonneg (h_copula p.1)
      ht.1 ⟨ht.2.1.le, ht.2.2.le⟩)
    (fun p => (hiTop p).mono fun t ht => copula_deriv_left_nonneg (h_copula p.1)
      ht.1 ⟨ht.2.1.le, ht.2.2.le⟩)
  have hmodel (θ : Θ) (θT : ΘT) (θC : ΘC) :=
    (copula_dependent_censoring_observed_density (μ θ θT θC)
      (hT_nonneg θT) (hC_nonneg θC) (hT_measurable θT) (hC_measurable θC)
      ((h_margins θ θT θC).1.trans (hT_density θT))
      ((h_margins θ θT θC).2.trans (hC_density θC))).2.2.1
      (h_joint_density θ θT θC) (𝒞 θ) (h_copula θ)
      (fun t c => by simpa only [(h_margins θ θT θC).1, (h_margins θ θT θC).2]
        using h_joint_cdf θ θT θC t c)
      (h_diff_left θ) (h_diff_right θ) (h_cont_left θ) (h_cont_right θ)
  have h₁ := hmodel θ₁ θT₁ θC₁
  have h₂ := hmodel θ₂ θT₂ θC₂
  simp only [(h_margins θ₁ θT₁ θC₁).1, (h_margins θ₁ θT₁ θC₁).2] at h₁
  simp only [(h_margins θ₂ θT₂ θC₂).1, (h_margins θ₂ θT₂ θC₂).2] at h₂
  have heT (B : Set ℝ) (hB : MeasurableSet B) :
      (∫⁻ t in B, ENNReal.ofReal ((1 - deriv (fun u => 𝒞 θ₁ u (cdf (μC θC₁) t))
        (cdf (μT θT₁) t)) * fT θT₁ t)) =
      ∫⁻ t in B, ENNReal.ofReal ((1 - deriv (fun u => 𝒞 θ₂ u (cdf (μC θC₂) t))
        (cdf (μT θT₂) t)) * fT θT₂ t) := by
    rw [← h₁.2.2.2.2.1 B hB, ← h₂.2.2.2.2.1 B hB, hobs]
  have heC (B : Set ℝ) (hB : MeasurableSet B) :
      (∫⁻ t in B, ENNReal.ofReal ((1 - deriv (fun v => 𝒞 θ₁ (cdf (μT θT₁) t) v)
        (cdf (μC θC₁) t)) * fC θC₁ t)) =
      ∫⁻ t in B, ENNReal.ofReal ((1 - deriv (fun v => 𝒞 θ₂ (cdf (μT θT₂) t) v)
        (cdf (μC θC₂) t)) * fC θC₂ t) := by
    rw [← h₁.2.2.2.2.2.2 B hB, ← h₂.2.2.2.2.2.2 B hB, hobs]
  have hT : θT₁ = θT₂ := by
    rcases hb with hz | hz
    · exact (hC1T θT₁ θT₂).1.mp (ratio_limit (μT θT₁) (μT θT₂)
        (hT_density θT₁) (hT_density θT₂) (hT_nonneg θT₁) (hT_nonneg θT₂)
        (hT_deriv θT₁) (hT_deriv θT₂) heT self_mem_nhdsWithin
        (fun _ => local_zero) (hnT₀ θT₂) (hz (θ₁, θT₁, θC₁)) (hz (θ₂, θT₂, θC₂)))
    · exact (hC1T θT₁ θT₂).2.mp (ratio_limit (μT θT₁) (μT θT₂)
        (hT_density θT₁) (hT_density θT₂) (hT_nonneg θT₁) (hT_nonneg θT₂)
        (hT_deriv θT₁) (hT_deriv θT₂) heT (eventually_gt_atTop (0 : ℝ))
        (fun _ => local_atTop) (hnTTop θT₂) (hz (θ₁, θT₁, θC₁)) (hz (θ₂, θT₂, θC₂)))
  have hC : θC₁ = θC₂ := by
    rcases ha with hz | hz
    · exact (hC1C θC₁ θC₂).1.mp (ratio_limit (μC θC₁) (μC θC₂)
        (hC_density θC₁) (hC_density θC₂) (hC_nonneg θC₁) (hC_nonneg θC₂)
        (hC_deriv θC₁) (hC_deriv θC₂) heC self_mem_nhdsWithin
        (fun _ => local_zero) (hnC₀ θC₂) (hz (θ₁, θT₁, θC₁)) (hz (θ₂, θT₂, θC₂)))
    · exact (hC1C θC₁ θC₂).2.mp (ratio_limit (μC θC₁) (μC θC₂)
        (hC_density θC₁) (hC_density θC₂) (hC_nonneg θC₁) (hC_nonneg θC₂)
        (hC_deriv θC₁) (hC_deriv θC₂) heC (eventually_gt_atTop (0 : ℝ))
        (fun _ => local_atTop) (hnCTop θC₂) (hz (θ₁, θT₁, θC₁)) (hz (θ₂, θT₂, θC₂)))
  refine ⟨hT, hC, fun hinj => hinj ?_⟩
  funext t
  change 𝒞 θ₁ (cdf (μT θT₁) t) (cdf (μC θC₁) t) =
    𝒞 θ₂ (cdf (μT θT₁) t) (cdf (μC θC₁) t)
  by_cases ht : (t : ℝ) = 0
  · rw [ht, cdf_zero_of_support (hT_density θT₁) (hT_support θT₁),
      cdf_zero_of_support (hC_density θC₁) (hC_support θC₁)]
    rw [(h_copula θ₁).zero_left 0 ⟨le_rfl, zero_le_one⟩,
      (h_copula θ₂).zero_left 0 ⟨le_rfl, zero_le_one⟩]
  · have hy := congrArg (fun ν : Measure (ℝ × Bool) => ν.map Prod.fst) hobs
    simp only [jointCensoredObsLaw, Measure.map_map measurable_fst measurable_censoredObsMap] at hy
    change (μ θ₁ θT₁ θC₁).map (fun p => min p.1 p.2) =
      (μ θ₂ θT₂ θC₂).map (fun p => min p.1 p.2) at hy
    have hf₁ := h₁.2.2.1 (t : ℝ)
    have hf₂ := h₂.2.2.1 (t : ℝ)
    rw [hy] at hf₁
    rw [← hT, ← hC] at hf₁ hf₂
    linarith

end WantedExt.Biology.CopulaCensoringIdentifiabilityWanted
