/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.PositionalInformation
public import MathlibExt.InformationTheory.ConditionalEntropy
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Distributions.Gaussian.Real


/-!
# Positional information of a noisy morphogen readout

`positionalInformation_eq_densityIntegral`
identifies finite mutual information with the nested density integral and proves its
nonnegativity under the stated measure identities and integrability hypotheses. Separately,
for `k = 1`, a uniform prior and a scalar Gaussian channel with a smooth strictly monotone
mean profile, measurable positive noise, a nonzero derivative and log-integrability, the
positional error is positive on `[0, L]`, the local Gaussian error entropy is integrable there,
and `gaussianApproximation L mean noise` equals
$\log_2 L - \frac{1}{L} \int_0^L \log_2\bigl(\sqrt{2 \pi e}\, \sigma_x(x)\bigr)\, dx$,
where `$\sigma_x(x)$` is `noise x / |deriv mean x|`. This approximation is not identified
with the exact mutual information.

## Main results

* `positionalInformation_eq_densityIntegral`:
  the density integral and the separate Gaussian approximation formula.

Source: J. O. Dubuis, G. Tkačik, E. F. Wieschaus, T. Gregor and W. Bialek,
"Positional information, in bits", PNAS 110(41) (2013), 16301–16308, Eqs. (1)–(4),
https://doi.org/10.1073/pnas.1315642110.

Source: G. Tkačik and T. Gregor, "The many bits of positional information", Development 148(2)
(2021), dev176065, Box 1, https://doi.org/10.1242/dev.176065.
-/

@[expose] public section

namespace Domains.Biology.Dynamics.PositionalInformation

open MeasureTheory
open scoped ENNReal ContDiff

open ProbabilityTheory

private lemma integral_log_gaussian (v : NNReal) (hv : 0 < (v : ℝ)) :
    -(∫ y, Real.logb 2 (gaussianPDFReal 0 v y) ∂gaussianReal 0 v) =
      (Real.log (Real.sqrt (2 * Real.pi * v)) + (1 / 2 : ℝ)) / Real.log 2 := by
  have hsq : Integrable (fun y : ℝ => y ^ 2) (gaussianReal 0 v) := by
    apply MemLp.integrable_sq
    exact memLp_of_mem_interior_integrableExpSet (by simp) 2
  have hm : (∫ y : ℝ, y ^ 2 ∂gaussianReal 0 v) = v := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := v)
    rw [variance_eq_integral (X := fun x : ℝ => x) measurable_id.aemeasurable] at h
    simpa using h
  have ha : 0 < Real.sqrt (2 * Real.pi * v) := by positivity
  have hlog (y : ℝ) : Real.logb 2 (gaussianPDFReal 0 v y) =
      (-Real.log (Real.sqrt (2 * Real.pi * v)) - y ^ 2 / (2 * v)) / Real.log 2 := by
    simp only [Real.logb, gaussianPDFReal, sub_zero]
    rw [Real.log_mul (inv_ne_zero ha.ne') (Real.exp_ne_zero _), Real.log_inv, Real.log_exp]
    ring
  simp_rw [hlog]
  rw [integral_div, integral_sub (integrable_const _) (hsq.div_const _), integral_const,
    integral_div, hm]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
  field_simp; ring

private lemma gaussian_entropy (σ : ℝ) (hσ : 0 < σ) :
    localGaussianErrorEntropy σ = Real.logb 2 (Real.sqrt (2 * Real.pi * Real.exp 1) * σ) := by
  let v : NNReal := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : 0 < (v : ℝ) := sq_pos_of_pos hσ
  change -(∫ y, Real.logb 2 (gaussianPDFReal 0 v y) ∂gaussianReal 0 v) = _
  rw [integral_log_gaussian v hv, Real.logb]
  change (Real.log (Real.sqrt (2 * Real.pi * σ ^ 2)) + (1 / 2 : ℝ)) / Real.log 2 = _
  congr 1
  rw [Real.log_sqrt (by positivity),
    Real.log_mul (Real.sqrt_pos.2 (by positivity)).ne' hσ.ne',
    Real.log_sqrt (by positivity),
    Real.log_mul (by positivity : 2 * Real.pi ≠ 0) (by positivity : σ ^ 2 ≠ 0),
    Real.log_mul (by positivity : 2 * Real.pi ≠ 0) (Real.exp_ne_zero 1),
    Real.log_pow, Real.log_exp]
  ring

/-- **Positional information as a nested density integral.**
Fix an integer $k \ge 1$ and a length $L > 0$. Let $\mu$ be the joint law of an embryonic position
$x \in [0, L]$ and a noisy, possibly multigene readout $g \in \mathbb{R}^k$, with normalized
measurable densities: a prior $p_X$ on $[0, L]$ (possibly nonuniform), a conditional readout density
$p(g \mid x)$ and the readout marginal $p_G(g) = \int_0^L p(g \mid x)\, p_X(x)\, dx$. If $\mu$ is
absolutely continuous with respect to the product of its marginals and the stated integrability
conditions hold, then the mutual information of $\mu$, in bits, is finite, equals the nested
density-ratio integral
$\int_0^L p_X(x) \int_{\mathbb{R}^k} p(g \mid x) \log_2 \frac{p(g \mid x)}{p_G(g)}\, dg\, dx$, and
is nonnegative.

For a scalar readout ($k = 1$) with the uniform prior $p_X = 1/L$ and a Gaussian conditional density
with mean $m(x)$ and standard deviation $\sigma(x)$, where $m$ is smooth and strictly monotone on
$[0, L]$ with $m'(x) \ne 0$ there, $\sigma$ is measurable and positive on $[0, L]$, and
$\log_2\bigl(\sqrt{2 \pi e}\, \sigma_x(x)\bigr)$ is integrable on $[0, L]$: the local positional
error $\sigma_x(x) = \sigma(x)/|m'(x)|$ is positive on $[0, L]$, its local Gaussian error entropy is
integrable on $[0, L]$, and the Gaussian approximation of the positional information equals
$\log_2 L - \frac{1}{L} \int_0^L \log_2\bigl(\sqrt{2 \pi e}\, \sigma_x(x)\bigr)\, dx$.

Scope: the approximation is intended for the regime $\sigma(x) \ll |m'(x)|\, L$; no small-noise
cutoff or approximation-error bound is asserted, and the approximation is not identified with the
exact mutual information.

Source: J. O. Dubuis, G. Tkačik, E. F. Wieschaus, T. Gregor and W. Bialek, "Positional information,
in bits", PNAS 110(41) (2013), 16301–16308, Eqs. (1)–(4), https://doi.org/10.1073/pnas.1315642110.

Source: G. Tkačik and T. Gregor, "The many bits of positional information", Development 148(2)
(2021), dev176065, Box 1, https://doi.org/10.1242/dev.176065. -/
public theorem positionalInformation_eq_densityIntegral (k : ℕ) (hk : 1 ≤ k)
    (L : ℝ) (hL : 0 < L) (pX : ℝ → ℝ) (pCond : ℝ → (Fin k → ℝ) → ℝ)
    (μ : ProbabilityMeasure (ℝ × (Fin k → ℝ)))
    (hpX : Measurable pX)
    (hpCond : Measurable (fun z : ℝ × (Fin k → ℝ) => pCond z.1 z.2))
    (hpX_nonneg : ∀ x ∈ Set.Icc 0 L, 0 ≤ pX x)
    (hpCond_nonneg : ∀ x ∈ Set.Icc 0 L, ∀ g, 0 ≤ pCond x g)
    (hPrior_integrable : IntegrableOn pX (Set.Icc 0 L))
    (hPrior_normalized : ∫ x in Set.Icc 0 L, pX x = 1)
    (hConditional_normalized : ∀ x ∈ Set.Icc 0 L,
      Integrable (pCond x) volume ∧ ∫ g, pCond x g = 1)
    (hJoint : μ.toMeasure = ((volume.restrict (Set.Icc 0 L)).prod volume).withDensity
      (fun z => ENNReal.ofReal (pX z.1 * pCond z.1 z.2)))
    (hPrior : μ.toMeasure.map Prod.fst = (volume.restrict (Set.Icc 0 L)).withDensity
      (fun x => ENNReal.ofReal (pX x)))
    (hMarginal : μ.toMeasure.map Prod.snd = volume.withDensity
      (fun g => ENNReal.ofReal (marginalDensity k L pX pCond g)))
    (hAC : μ.toMeasure ≪ productMarginals k μ)
    (hLLR : Integrable (MeasureTheory.llr μ.toMeasure (productMarginals k μ)) μ.toMeasure)
    (hInformation_integrable : Integrable
      (fun z : ℝ × (Fin k → ℝ) => pX z.1 * pCond z.1 z.2 *
        Real.logb 2 (pCond z.1 z.2 / marginalDensity k L pX pCond z.2))
      ((volume.restrict (Set.Icc 0 L)).prod volume))
    (hInner_integrable : ∀ᵐ x ∂volume.restrict (Set.Icc 0 L), Integrable
      (fun g => pCond x g * Real.logb 2 (pCond x g / marginalDensity k L pX pCond g)) volume) :
    InformationTheory.measureMutualInformation μ ≠ ⊤ ∧
      (InformationTheory.measureMutualInformation μ).toReal = densityInformation k L pX pCond ∧
      0 ≤ densityInformation k L pX pCond ∧
      ∀ (mean noise : ℝ → ℝ),
        k = 1 →
        (∀ x ∈ Set.Icc 0 L, pX x = 1 / L) →
        ContDiff ℝ ∞ mean →
        (StrictMonoOn mean (Set.Icc 0 L) ∨ StrictAntiOn mean (Set.Icc 0 L)) →
        Measurable noise →
        (∀ x ∈ Set.Icc 0 L, 0 < noise x) →
        (∀ x ∈ Set.Icc 0 L, deriv mean x ≠ 0) →
        (∀ x ∈ Set.Icc 0 L, ∀ g : ℝ, pCond x (fun _ => g) =
          ProbabilityTheory.gaussianPDFReal (mean x) ⟨noise x ^ 2, sq_nonneg (noise x)⟩ g) →
        IntegrableOn (fun x => Real.logb 2
          (Real.sqrt (2 * Real.pi * Real.exp 1) * positionalError mean noise x)) (Set.Icc 0 L) →
        (∀ x ∈ Set.Icc 0 L, 0 < positionalError mean noise x) ∧
        IntegrableOn (fun x => localGaussianErrorEntropy (positionalError mean noise x))
          (Set.Icc 0 L) ∧
        gaussianApproximation L mean noise =
          Real.logb 2 L - (1 / L) * ∫ x in Set.Icc 0 L, Real.logb 2
            (Real.sqrt (2 * Real.pi * Real.exp 1) * positionalError mean noise x)
    := by
  have _ := And.intro hk (And.intro hL
    (And.intro hPrior_integrable (And.intro hPrior_normalized hConditional_normalized)))
  let ξ : Measure (ℝ × (Fin k → ℝ)) := (volume.restrict (Set.Icc 0 L)).prod volume
  let ν := productMarginals k μ
  have hνprob : IsProbabilityMeasure ν := by
    dsimp [ν, productMarginals]
    infer_instance
  let _ := hνprob
  have hμξ : μ.toMeasure ≪ ξ := by
    rw [hJoint]
    exact withDensity_absolutelyContinuous _ _
  have hqnonneg (g : Fin k → ℝ) : 0 ≤ marginalDensity k L pX pCond g := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact mul_nonneg (hpCond_nonneg x hx g) (hpX_nonneg x hx)
  have hqmeas : Measurable (marginalDensity k L pX pCond) := by
    have hm : Measurable (fun z : (Fin k → ℝ) × ℝ => pCond z.2 z.1 * pX z.2) :=
      (hpCond.comp measurable_swap).mul (hpX.comp measurable_snd)
    exact hm.stronglyMeasurable.integral_prod_right.measurable
  have hνdensity : ν = ξ.withDensity (fun z =>
      ENNReal.ofReal (pX z.1) * ENNReal.ofReal (marginalDensity k L pX pCond z.2)) := by
    dsimp [ν, productMarginals]
    rw [hPrior, hMarginal]
    exact prod_withDensity hpX.ennreal_ofReal hqmeas.ennreal_ofReal
  have hνξ : ν ≪ ξ := by
    rw [hνdensity]
    exact withDensity_absolutelyContinuous _ _
  have hmem : ∀ᵐ z ∂ξ, z.1 ∈ Set.Icc 0 L := by
    dsimp [ξ]
    rw [Measure.restrict_prod_eq_prod_univ]
    exact (ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)).mono fun z hz => hz.1
  have hjmeas : Measurable (fun z : ℝ × (Fin k → ℝ) =>
      ENNReal.ofReal (pX z.1 * pCond z.1 z.2)) :=
    ((hpX.comp measurable_fst).mul hpCond).ennreal_ofReal
  have hpmeas : Measurable (fun z : ℝ × (Fin k → ℝ) =>
      ENNReal.ofReal (pX z.1) * ENNReal.ofReal (marginalDensity k L pX pCond z.2)) :=
    (hpX.ennreal_ofReal.comp measurable_fst).mul (hqmeas.ennreal_ofReal.comp measurable_snd)
  have hjderiv : μ.toMeasure.rnDeriv ξ =ᵐ[ξ]
      fun z => ENNReal.ofReal (pX z.1 * pCond z.1 z.2) := by
    rw [hJoint]
    exact Measure.rnDeriv_withDensity ξ hjmeas
  have hpderiv : ν.rnDeriv ξ =ᵐ[ξ] fun z =>
      ENNReal.ofReal (pX z.1) * ENNReal.ofReal (marginalDensity k L pX pCond z.2) := by
    rw [hνdensity]
    exact Measure.rnDeriv_withDensity ξ hpmeas
  have hlog : (fun z => llr μ.toMeasure ν z / Real.log 2) =ᵐ[μ.toMeasure]
      fun z => Real.logb 2 (pCond z.1 z.2 / marginalDensity k L pX pCond z.2) := by
    filter_upwards [hAC (Measure.rnDeriv_eq_div hμξ hνξ), hμξ hjderiv,
      hμξ hpderiv, hμξ hmem, Measure.rnDeriv_pos hμξ] with z hr hj hp hz hn
    have hpx : pX z.1 ≠ 0 := by
      intro he
      rw [hj, he, zero_mul, ENNReal.ofReal_zero] at hn
      exact (lt_irrefl 0) hn
    have hprod : 0 ≤ pX z.1 * pCond z.1 z.2 :=
      mul_nonneg (hpX_nonneg z.1 hz) (hpCond_nonneg z.1 hz z.2)
    change μ.toMeasure.rnDeriv ν z = μ.toMeasure.rnDeriv ξ z / ν.rnDeriv ξ z at hr
    change Real.log ((μ.toMeasure.rnDeriv ν z).toReal) / Real.log 2 = _
    rw [hr, hj, hp, ENNReal.toReal_div, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hprod, ENNReal.toReal_ofReal (hpX_nonneg z.1 hz),
      ENNReal.toReal_ofReal (hqnonneg z.2), Real.logb]
    congr 2
    by_cases hq : marginalDensity k L pX pCond z.2 = 0
    · simp [hq]
    · field_simp
  have hfinite : InformationTheory.measureMutualInformation μ ≠ ⊤ := by
    exact ENNReal.div_ne_top (InformationTheory.klDiv_ne_top hAC hLLR)
      (ne_of_gt (ENNReal.ofReal_pos.mpr (Real.log_pos (by norm_num))))
  have heq : (InformationTheory.measureMutualInformation μ).toReal =
      densityInformation k L pX pCond := by
    calc
      (InformationTheory.measureMutualInformation μ).toReal =
          ∫ z, llr μ.toMeasure ν z / Real.log 2 ∂μ.toMeasure := by
        unfold InformationTheory.measureMutualInformation
        rw [ENNReal.toReal_div, ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num))]
        change (InformationTheory.klDiv μ.toMeasure ν).toReal / Real.log 2 = _
        rw [InformationTheory.toReal_klDiv_of_measure_eq
          (show μ.toMeasure ≪ ν from hAC) (by simp), integral_div]
      _ = ∫ z, Real.logb 2 (pCond z.1 z.2 / marginalDensity k L pX pCond z.2)
          ∂μ.toMeasure := integral_congr_ae hlog
      _ = ∫ z, pX z.1 * pCond z.1 z.2 *
          Real.logb 2 (pCond z.1 z.2 / marginalDensity k L pX pCond z.2) ∂ξ := by
        rw [hJoint, integral_withDensity_eq_integral_toReal_smul hjmeas
          (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top)]
        apply integral_congr_ae
        filter_upwards [hmem] with z hz
        rw [ENNReal.toReal_ofReal (mul_nonneg (hpX_nonneg z.1 hz)
          (hpCond_nonneg z.1 hz z.2)), smul_eq_mul]
      _ = densityInformation k L pX pCond := by
        rw [integral_prod _ hInformation_integrable]
        unfold densityInformation
        apply integral_congr_ae
        filter_upwards [hInner_integrable] with x hx
        simp only [mul_assoc, integral_const_mul]
  refine ⟨hfinite, heq, heq ▸ ENNReal.toReal_nonneg, ?_⟩
  intro mean noise hk1 hprior hmean hmono hnoise hn hd hcond hint
  have hpos : ∀ x ∈ Set.Icc 0 L, 0 < positionalError mean noise x := by
    intro x hx
    exact div_pos (hn x hx) (abs_pos.mpr (hd x hx))
  have hent : (fun x => localGaussianErrorEntropy (positionalError mean noise x))
      =ᵐ[volume.restrict (Set.Icc 0 L)] fun x => Real.logb 2
        (Real.sqrt (2 * Real.pi * Real.exp 1) * positionalError mean noise x) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact gaussian_entropy _ (hpos x hx)
  refine ⟨hpos, hint.congr hent.symm, ?_⟩
  unfold gaussianApproximation
  rw [integral_congr_ae hent]

end Domains.Biology.Dynamics.PositionalInformation
