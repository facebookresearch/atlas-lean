/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gamma
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import MathlibExt.Probability.Distributions.Gamma

/-!
# Infection–onset–death convolution and the symptomatic case fatality risk

The delay model of J. T. Wu, K. Leung, M. Bushman, et al., *Estimating clinical severity of
COVID-19 from the transmission dynamics in Wuhan, China*, Nature Medicine 26 (2020), 506–510,
Methods (the incidence rates of infection, onset and death), and the bias of the crude ratio of
deaths to cases during an epidemic, which A. C. Ghani, C. A. Donnelly, D. R. Cox, et al.,
*Methods for estimating the case fatality ratio for a novel, emerging infectious disease*,
American Journal of Epidemiology 162 (2005), 479–486, describe.

## Model

Time runs over `ℝ`. `Ainf t ≥ 0` is the incidence of infection, `Psym ∈ (0, 1]` the probability
that an infection becomes symptomatic, and `fInc` and `fOd` are the probability densities of the
incubation period and of the time from symptom onset to death: nonnegative, with integral `1`,
and `0` on `(-∞, 0)`. The symptomatic case fatality risk, the probability of dying given
symptomatic infection, is `sCFR ∈ [0, 1]`. The incidences of symptom onset and of death are the
delay convolutions

* `Aon t = Psym * ∫ u in Ioi 0, Ainf (t - u) * fInc u`,
* `Ad t = sCFR * ∫ u in Ioi 0, Aon (t - u) * fOd u`,

the cumulative numbers of cases and of deaths are `Ω t = ∫ s in Iic t, Aon s` and
`D t = ∫ s in Iic t, Ad s`, and `M s = ∫ u in Ioi 0, exp (s * u) * fOd u` is the moment
generating function of the onset-to-death delay. The source writes the convolutions as
`∫₀ᵗ Ainf(u) fInc(t - u) du`, for an epidemic seeded at time `0`; for an incidence that vanishes
before time `0` this is the same integral. The source's age groups, transmission model and
likelihood are not modelled here.

The integrals are Bochner integrals, which are `0` when the integrand is not integrable, and the
ratios are read with `x / 0 = 0`.

## Main result

* `infection_onset_death_convolution`: for a completed epidemic, with finitely many cases in
  all, the cumulative deaths tend to `sCFR` times the final number of cases; under exponential
  growth `Aon t = c * exp (r * t)` with `c > 0` and `∫₀^∞ e^{-ru} fOd(u) du < ∞`, the ratios
  `Ad t / Aon t` and, for `r > 0`, `D t / Ω t` are `sCFR * M (-r)`, where `M (-r) < 1` for
  `r > 0` and `M (-r) = (1 + r / b) ^ (-k)` for a gamma delay of shape `k > 0` and rate `b > 0`
  (the finiteness condition then forces `r > -b`); and when a fraction `ε ∈ (0, 1]` of the
  cases is confirmed, the ratios of deaths to confirmed cases are `ε⁻¹` times those of deaths
  to cases.

The gamma case is the moment generating function of the gamma distribution,
`ProbabilityTheory.mgf_gammaMeasure_of_lt`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Convolution ENNReal Topology

namespace Domains.Biology.Epidemiology.InfectionOnsetDeath

-- A function vanishing on `(-∞, 0)` has the same integral over `(0, ∞)` as over `ℝ`.
private lemma setIntegral_Ioi_eq_integral {f : ℝ → ℝ} (hf : ∀ u < 0, f u = 0) :
    ∫ u in Ioi 0, f u = ∫ u, f u := by
  rw [setIntegral_congr_set Ioi_ae_eq_Ici, setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro u hu
  exact hf u (by simpa using hu)

-- For `f` vanishing on `(-∞, 0)`, the delay integral over `(0, ∞)` is Mathlib's convolution
-- `f ⋆ A` over `ℝ`.
private lemma setIntegral_Ioi_eq_convolution {f : ℝ → ℝ} (hf : ∀ u < 0, f u = 0) (A : ℝ → ℝ)
    (t : ℝ) :
    ∫ u in Ioi 0, A (t - u) * f u = (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] A) t := by
  rw [setIntegral_Ioi_eq_integral fun u hu => by simp [hf u hu], convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, mul_comm]

/-- For `f = 0` on `(-∞, 0)`, a delay `B t = s * ∫₀^∞ A (t - u) f u du` is `s * (f ⋆ A) t`. -/
private lemma delay_eq_convolution {A f B : ℝ → ℝ} {s : ℝ} (hf : ∀ u < 0, f u = 0)
    (hB : ∀ t, B t = s * ∫ u in Ioi 0, A (t - u) * f u) :
    B = fun t => s * (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] A) t :=
  funext fun t => by rw [hB, setIntegral_Ioi_eq_convolution hf]

-- The cumulative integrals `∫_{-∞}^t g` of an integrable `g` tend to `∫ g` as `t → ∞`.
private lemma tendsto_setIntegral_Iic {g : ℝ → ℝ} (hg : Integrable g) :
    Tendsto (fun t => ∫ s in Iic t, g s) atTop (𝓝 (∫ s, g s)) := by
  have h := tendsto_setIntegral_of_monotone (μ := volume) (f := g) (s := fun t : ℝ => Iic t)
    (fun _ => measurableSet_Iic) (fun _ _ hab => Iic_subset_Iic.2 hab)
    (by rw [iUnion_Iic]; exact hg.integrableOn)
  rwa [iUnion_Iic, Measure.restrict_univ] at h

-- Fubini for one delay: the delay convolution of an integrable incidence is integrable, and its
-- total is `s` times the total of the incidence.
private lemma integral_delay {A f B : ℝ → ℝ} {s : ℝ} (hf_supp : ∀ u < 0, f u = 0)
    (hf_one : ∫ u, f u = 1) (hB : ∀ t, B t = s * ∫ u in Ioi 0, A (t - u) * f u)
    (hA : Integrable A) :
    Integrable B ∧ ∫ t, B t = s * ∫ t, A t := by
  have hf : Integrable f := Integrable.of_integral_ne_zero (by rw [hf_one]; exact one_ne_zero)
  have hconv := delay_eq_convolution hf_supp hB
  have hint : Integrable (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] A) :=
    hf.integrable_convolution _ hA
  refine ⟨hconv ▸ hint.const_mul s, ?_⟩
  rw [hconv, integral_const_mul, integral_convolution _ hf hA]
  simp [hf_one]

-- The delay convolution of an exponential incidence: `e^{r (t - u)} = e^{r t} e^{-r u}` factors
-- it.
private lemma delay_of_exp {A f B : ℝ → ℝ} {s c r : ℝ}
    (hB : ∀ t, B t = s * ∫ u in Ioi 0, A (t - u) * f u) (hA : ∀ t, A t = c * exp (r * t))
    (t : ℝ) :
    B t = s * (∫ u in Ioi 0, exp (-r * u) * f u) * (c * exp (r * t)) := by
  have h : ∀ u, A (t - u) * f u = c * exp (r * t) * (exp (-r * u) * f u) := by
    intro u
    rw [hA, show r * (t - u) = r * t + -r * u by ring, exp_add]
    ring
  rw [hB]
  simp_rw [h, integral_const_mul]
  ring

-- For `r > 0`, the transform `∫₀^∞ e^{-r u} f(u) du` of a probability density `f` on `[0, ∞)`
-- is below `1`, as `e^{-r u} < 1` for `u > 0`.
private lemma laplace_lt_one {f : ℝ → ℝ} (hf0 : ∀ u, 0 ≤ f u) (hfs : ∀ u < 0, f u = 0)
    (hf1 : ∫ u, f u = 1) {r : ℝ} (hr : 0 < r) :
    ∫ u in Ioi 0, exp (-r * u) * f u < 1 := by
  have hfi : Integrable f := Integrable.of_integral_ne_zero (by rw [hf1]; exact one_ne_zero)
  have hIoi : ∫ u in Ioi 0, f u = 1 := by rw [setIntegral_Ioi_eq_integral hfs, hf1]
  have hexp_le : ∀ u ∈ Ioi (0 : ℝ), exp (-r * u) ≤ 1 := fun u hu =>
    exp_le_one_iff.2 (by nlinarith [mem_Ioi.1 hu])
  have hgi : IntegrableOn (fun u => exp (-r * u) * f u) (Ioi 0) := by
    refine hfi.integrableOn.mono' ?_ ?_
    · exact ((continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable).mul
        hfi.aestronglyMeasurable.restrict
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le, Real.norm_of_nonneg (hf0 u)]
      exact mul_le_of_le_one_left (hf0 u) (hexp_le u hu)
  have hdiff : ∫ u in Ioi 0, (1 - exp (-r * u)) * f u =
      1 - ∫ u in Ioi 0, exp (-r * u) * f u := by
    simp_rw [sub_mul, one_mul]
    rw [integral_sub hfi.integrableOn hgi, hIoi]
  have hpos : 0 < ∫ u in Ioi 0, (1 - exp (-r * u)) * f u := by
    have hnn : 0 ≤ᵐ[volume.restrict (Ioi 0)] fun u => (1 - exp (-r * u)) * f u := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact mul_nonneg (by linarith [hexp_le u hu]) (hf0 u)
    have hint : IntegrableOn (fun u => (1 - exp (-r * u)) * f u) (Ioi 0) := by
      simp_rw [sub_mul, one_mul]
      exact hfi.integrableOn.sub hgi
    rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hint]
    have hsupp : Function.support (fun u => (1 - exp (-r * u)) * f u) ∩ Ioi 0 =
        Function.support f ∩ Ioi 0 := by
      ext u
      simp only [mem_inter_iff, Function.mem_support, mem_Ioi]
      constructor
      · rintro ⟨h, hu⟩
        exact ⟨fun h0 => h (by rw [h0, mul_zero]), hu⟩
      · rintro ⟨h, hu⟩
        refine ⟨mul_ne_zero ?_ h, hu⟩
        have : exp (-r * u) < 1 := exp_lt_one_iff.2 (by nlinarith)
        linarith
    rw [hsupp]
    exact (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ hf0) hfi.integrableOn).1
      (by rw [hIoi]; exact one_pos)
  linarith

-- For the gamma density, `∫₀^∞ e^{-r u} γ_{k,b}(u) du < ∞` forces `r > -b`.
private lemma neg_lt_of_integrableOn_gamma {k b r : ℝ} (hk : 0 < k) (hb : 0 < b)
    (h : IntegrableOn (fun u => exp (-r * u) * gammaPDFReal k b u) (Ioi 0)) : -b < r := by
  by_contra hr
  refine not_integrable_exp_mul_gammaMeasure hk hb (t := -r) (by linarith [not_lt.1 hr]) ?_
  rw [integrable_gammaMeasure_iff]
  simp_rw [toReal_gammaPDF hk hb, smul_eq_mul]
  have hsupp : Function.support (fun x => gammaPDFReal k b x * exp (-r * x)) ⊆ Ici 0 := by
    intro x hx
    by_contra hx'
    exact hx (by simp [gammaPDFReal, show ¬ 0 ≤ x from hx'])
  rw [← integrableOn_iff_integrable_of_support_subset hsupp,
    integrableOn_Ici_iff_integrableOn_Ioi]
  simpa only [mul_comm] using h

-- The transform of the gamma density, from its moment generating function `hmgf`.
private lemma laplace_gammaPDFReal {k b r : ℝ} (hk : 0 < k) (hb : 0 < b) (hr : -b < r)
    (hmgf : mgf id (gammaMeasure k b) (-r) = (b / (b - -r)) ^ k) :
    ∫ u in Ioi 0, exp (-r * u) * gammaPDFReal k b u = (1 + r / b) ^ (-k) := by
  rw [mgf, integral_gammaMeasure_eq_integral_smul] at hmgf
  simp_rw [toReal_gammaPDF hk hb, smul_eq_mul, id_eq] at hmgf
  have hsupp : ∀ u < 0, exp (-r * u) * gammaPDFReal k b u = 0 := fun u hu => by
    simp [gammaPDFReal, not_le.2 hu]
  rw [setIntegral_Ioi_eq_integral hsupp]
  simp_rw [mul_comm (exp _)]
  rw [hmgf]
  have h1 : 0 < 1 + r / b := by
    have : -1 < r / b := by rw [lt_div_iff₀ hb]; linarith
    linarith
  rw [Real.rpow_neg h1.le, ← Real.inv_rpow h1.le]
  congr 1
  field_simp
  ring

/-- **Infection–onset–death convolution and the symptomatic case fatality risk.** Let
$A_{\mathrm{inf}} \ge 0$ be a Lebesgue measurable incidence of infection on $\mathbb{R}$,
$P_{\mathrm{sym}} \in (0, 1]$ the probability that an infection becomes symptomatic, and
$f_{\mathrm{inc}}$ and $f_{\mathrm{od}}$ the probability densities (nonnegative, with integral
$1$) of the incubation period and of the time from symptom onset to death, both $0$ on
$(-\infty, 0)$. Let $\mathrm{sCFR} \in [0, 1]$ be the symptomatic case fatality risk. The
incidences of onset and death are
$A_{\mathrm{on}}(t) = P_{\mathrm{sym}} \int_0^\infty A_{\mathrm{inf}}(t-u) f_{\mathrm{inc}}(u)\, du$
and
$A_{\mathrm{d}}(t) = \mathrm{sCFR} \int_0^\infty A_{\mathrm{on}}(t-u) f_{\mathrm{od}}(u)\, du$,
the cumulative cases and deaths are $\Omega(t) = \int_{-\infty}^t A_{\mathrm{on}}$ and
$D(t) = \int_{-\infty}^t A_{\mathrm{d}}$, and
$M_{\mathrm{od}}(s) = \int_0^\infty e^{su} f_{\mathrm{od}}(u)\, du$. These integrals are Bochner
integrals, which are $0$ when the integrand is not integrable, and ratios are read with
$x / 0 = 0$. The conditions $\int_{\mathbb{R}} A_{\mathrm{on}} < \infty$ and
$\int_0^\infty e^{-ru} f_{\mathrm{od}}(u)\, du < \infty$ below are on integrals of nonnegative
functions, with values in $[0, \infty]$.

1. **Completed epidemic.** If $\int_{\mathbb{R}} A_{\mathrm{on}} < \infty$, then
   $A_{\mathrm{on}}$ and $A_{\mathrm{d}}$ are integrable, and, as $t \to \infty$,
   $\Omega(t) \to \Omega(\infty) = \int_{\mathbb{R}} A_{\mathrm{on}}$ and
   $D(t) \to \mathrm{sCFR} \cdot \Omega(\infty)$; if also $\Omega(\infty) > 0$, then
   $D(t) / \Omega(t) \to \mathrm{sCFR}$.
2. **Exponential growth.** If $A_{\mathrm{on}}(t) = c\, e^{rt}$ for all $t$, with $c > 0$, and
   $\int_0^\infty e^{-ru} f_{\mathrm{od}}(u)\, du < \infty$, then
   $A_{\mathrm{d}}(t) / A_{\mathrm{on}}(t) = \mathrm{sCFR} \cdot M_{\mathrm{od}}(-r)$ for all
   $t$. If moreover $r > 0$, then
   $D(t) / \Omega(t) = \mathrm{sCFR} \cdot M_{\mathrm{od}}(-r)$ for all $t$,
   $M_{\mathrm{od}}(-r) < 1$, and $\mathrm{sCFR} \cdot M_{\mathrm{od}}(-r) \le \mathrm{sCFR}$,
   strictly when $\mathrm{sCFR} > 0$. If $f_{\mathrm{od}}$ is the gamma density with shape
   $k > 0$ and rate $b > 0$, `gammaPDFReal k b`, equal to $b^k u^{k-1} e^{-bu} / \Gamma(k)$ for
   $u \ge 0$ and to $0$ for $u < 0$, then $M_{\mathrm{od}}(-r) = (1 + r/b)^{-k}$.
3. **Ascertainment.** Let $\varepsilon \in (0, 1]$, and let $\varepsilon A_{\mathrm{on}}$ and
   $\varepsilon \Omega$ be the confirmed onsets and cases. Then $1/\varepsilon \ge 1$, and for
   all $t$ the ratio $A_{\mathrm{d}}(t) / (\varepsilon A_{\mathrm{on}}(t))$ is
   $\varepsilon^{-1}$ times $A_{\mathrm{d}}(t) / A_{\mathrm{on}}(t)$, and
   $D(t) / (\varepsilon \Omega(t))$ is $\varepsilon^{-1}$ times $D(t) / \Omega(t)$. Under the
   hypotheses of item 2, $A_{\mathrm{d}}(t) / (\varepsilon A_{\mathrm{on}}(t))$ is
   $\mathrm{sCFR} \cdot M_{\mathrm{od}}(-r) / \varepsilon$ for all $t$, and, if $r > 0$, so is
   $D(t) / (\varepsilon \Omega(t))$, with $M_{\mathrm{od}}(-r) < 1$.

The model is that of J. T. Wu, K. Leung, M. Bushman, et al., Nature Medicine 26 (2020) 506–510,
Methods: the incidences of infection, onset and death, confirmed cases observed with
ascertainment rate $\varepsilon$, and all deaths confirmed. A. C. Ghani, C. A. Donnelly,
D. R. Cox, et al., American Journal of Epidemiology 162 (2005) 479–486, describe how the ratio of
deaths to cases underestimates the case fatality ratio during an epidemic. -/
theorem infection_onset_death_convolution {Ainf fInc fOd Aon Ad Ω D M : ℝ → ℝ} {Psym sCFR : ℝ}
    (hAinf : ∀ t, 0 ≤ Ainf t) (hAinf_meas : AEStronglyMeasurable Ainf) (hPsym : Psym ∈ Ioc 0 1)
    (hInc_nonneg : ∀ u, 0 ≤ fInc u) (hInc_supp : ∀ u < 0, fInc u = 0)
    (hInc_one : ∫ u, fInc u = 1)
    (hOd_nonneg : ∀ u, 0 ≤ fOd u) (hOd_supp : ∀ u < 0, fOd u = 0) (hOd_one : ∫ u, fOd u = 1)
    (hsCFR : sCFR ∈ Icc 0 1)
    (hAon : ∀ t, Aon t = Psym * ∫ u in Ioi 0, Ainf (t - u) * fInc u)
    (hAd : ∀ t, Ad t = sCFR * ∫ u in Ioi 0, Aon (t - u) * fOd u)
    (hΩ : ∀ t, Ω t = ∫ s in Iic t, Aon s) (hD : ∀ t, D t = ∫ s in Iic t, Ad s)
    (hM : ∀ s, M s = ∫ u in Ioi 0, exp (s * u) * fOd u) :
    (∫⁻ t, ENNReal.ofReal (Aon t) < ∞ →
      Integrable Aon ∧ Integrable Ad ∧ Tendsto Ω atTop (𝓝 (∫ t, Aon t)) ∧
        Tendsto D atTop (𝓝 (sCFR * ∫ t, Aon t)) ∧
        (0 < ∫ t, Aon t → Tendsto (fun t => D t / Ω t) atTop (𝓝 sCFR))) ∧
    (∀ c r : ℝ, 0 < c → (∀ t, Aon t = c * exp (r * t)) →
      ∫⁻ u in Ioi 0, ENNReal.ofReal (exp (-r * u) * fOd u) < ∞ →
      (∀ t, Ad t / Aon t = sCFR * M (-r)) ∧
      (0 < r → (∀ t, D t / Ω t = sCFR * M (-r)) ∧ M (-r) < 1 ∧ sCFR * M (-r) ≤ sCFR ∧
        (0 < sCFR → sCFR * M (-r) < sCFR)) ∧
      ∀ k b : ℝ, 0 < k → 0 < b → fOd = gammaPDFReal k b → M (-r) = (1 + r / b) ^ (-k)) ∧
    ∀ ε ∈ Ioc (0 : ℝ) 1,
      (1 ≤ ε⁻¹ ∧ ∀ t, Ad t / (ε * Aon t) = ε⁻¹ * (Ad t / Aon t) ∧
        D t / (ε * Ω t) = ε⁻¹ * (D t / Ω t)) ∧
      ∀ c r : ℝ, 0 < c → (∀ t, Aon t = c * exp (r * t)) →
        ∫⁻ u in Ioi 0, ENNReal.ofReal (exp (-r * u) * fOd u) < ∞ →
        (∀ t, Ad t / (ε * Aon t) = sCFR * M (-r) / ε) ∧
        (0 < r → (∀ t, D t / (ε * Ω t) = sCFR * M (-r) / ε) ∧ M (-r) < 1) := by
  have hOd_int : Integrable fOd :=
    Integrable.of_integral_ne_zero (by rw [hOd_one]; exact one_ne_zero)
  -- Item 2, which item 3 reuses.
  have item2 : ∀ c r : ℝ, 0 < c → (∀ t, Aon t = c * exp (r * t)) →
      ∫⁻ u in Ioi 0, ENNReal.ofReal (exp (-r * u) * fOd u) < ∞ →
      (∀ t, Ad t / Aon t = sCFR * M (-r)) ∧
      (0 < r → (∀ t, D t / Ω t = sCFR * M (-r)) ∧ M (-r) < 1 ∧ sCFR * M (-r) ≤ sCFR ∧
        (0 < sCFR → sCFR * M (-r) < sCFR)) ∧
      ∀ k b : ℝ, 0 < k → 0 < b → fOd = gammaPDFReal k b → M (-r) = (1 + r / b) ^ (-k) := by
    intro c r hc hexp hfin
    have hMr : M (-r) = ∫ u in Ioi 0, exp (-r * u) * fOd u := hM (-r)
    have hAd_exp : ∀ t, Ad t = sCFR * M (-r) * (c * exp (r * t)) := fun t => by
      rw [delay_of_exp hAd hexp t, hMr]
    have hint : IntegrableOn (fun u => exp (-r * u) * fOd u) (Ioi 0) := by
      refine ⟨((continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable).mul
        hOd_int.aestronglyMeasurable.restrict, ?_⟩
      exact (hasFiniteIntegral_iff_ofReal
        (ae_of_all _ fun u => mul_nonneg (exp_pos _).le (hOd_nonneg u))).2 hfin
    refine ⟨fun t => ?_, fun hr => ?_, fun k b hk hb hgam => ?_⟩
    · rw [hAd_exp, hexp]
      field_simp
    · have hΩt : ∀ t, Ω t = c * (exp (r * t) / r) := fun t => by
        rw [hΩ]
        simp_rw [hexp]
        rw [integral_const_mul, integral_exp_mul_Iic hr]
      have hDt : ∀ t, D t = sCFR * M (-r) * (c * (exp (r * t) / r)) := fun t => by
        rw [hD]
        simp_rw [hAd_exp]
        rw [integral_const_mul, integral_const_mul, integral_exp_mul_Iic hr]
      have hlt : M (-r) < 1 := hMr ▸ laplace_lt_one hOd_nonneg hOd_supp hOd_one hr
      refine ⟨fun t => ?_, hlt, mul_le_of_le_one_right hsCFR.1 hlt.le,
        fun hs => mul_lt_of_lt_one_right hs hlt⟩
      rw [hDt, hΩt]
      have : c * (exp (r * t) / r) ≠ 0 := by positivity
      field_simp
    · subst hgam
      have hrb : -b < r := neg_lt_of_integrableOn_gamma hk hb hint
      rw [hMr, laplace_gammaPDFReal hk hb hrb (mgf_gammaMeasure_of_lt hk hb (by linarith))]
  refine ⟨fun hfin => ?_, item2, fun ε hε => ⟨⟨?_, fun t => ⟨?_, ?_⟩⟩, ?_⟩⟩
  · -- Item 1.
    have hInc_int : Integrable fInc :=
      Integrable.of_integral_ne_zero (by rw [hInc_one]; exact one_ne_zero)
    have hAon_meas : AEStronglyMeasurable Aon := by
      rw [delay_eq_convolution hInc_supp hAon]
      exact (hInc_int.aestronglyMeasurable.convolution _ hAinf_meas).const_mul Psym
    have hAon_nonneg : ∀ t, 0 ≤ Aon t := fun t => by
      rw [hAon]
      exact mul_nonneg hPsym.1.le
        (setIntegral_nonneg measurableSet_Ioi fun u _ => mul_nonneg (hAinf _) (hInc_nonneg u))
    have hAon_int : Integrable Aon :=
      ⟨hAon_meas, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hAon_nonneg)).2 hfin⟩
    obtain ⟨hAd_int, hAd_total⟩ := integral_delay hOd_supp hOd_one hAd hAon_int
    have hΩlim : Tendsto Ω atTop (𝓝 (∫ t, Aon t)) :=
      funext hΩ ▸ tendsto_setIntegral_Iic hAon_int
    have hDlim : Tendsto D atTop (𝓝 (sCFR * ∫ t, Aon t)) :=
      hAd_total ▸ funext hD ▸ tendsto_setIntegral_Iic hAd_int
    refine ⟨hAon_int, hAd_int, hΩlim, hDlim, fun hpos => ?_⟩
    have := hDlim.div hΩlim hpos.ne'
    rwa [mul_div_cancel_right₀ _ hpos.ne'] at this
  · exact (one_le_inv₀ hε.1).2 hε.2
  · rw [div_mul_eq_div_div_swap, div_eq_inv_mul]
  · rw [div_mul_eq_div_div_swap, div_eq_inv_mul]
  · intro c r hc hexp hfin
    obtain ⟨h1, h2, -⟩ := item2 c r hc hexp hfin
    refine ⟨fun t => ?_, fun hr => ⟨fun t => ?_, (h2 hr).2.1⟩⟩
    · rw [div_mul_eq_div_div_swap, h1, div_eq_mul_inv]
    · rw [div_mul_eq_div_div_swap, (h2 hr).1, div_eq_mul_inv]

end Domains.Biology.Epidemiology.InfectionOnsetDeath
