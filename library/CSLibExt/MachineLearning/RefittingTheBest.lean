/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Causality.MissingData.GaussianSelection
import MathlibExt.Algebra.AffineRecurrence
import MathlibExt.Algebra.AffineRecurrenceConvergence
import MathlibExt.Probability.Distributions.GaussianCdf
import MathlibExt.Probability.Statistics.GaussianSelection
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Refitting a Gaussian law to the best samples

To find a large value of a reward, one draws samples from a Gaussian law, keeps the best ones, fits
a new Gaussian law to them and starts again. How far does the search go?

Only one case is treated: the reward increases strictly with $x \in \mathbb R$, so that only the
order of the samples matters, and the fit uses the exact mean and variance of the kept part, as
with infinitely many samples. From $\mathcal N(\mu, \sigma^2)$ with $\sigma > 0$ one keeps the part
at or above $\mu + \sigma z$, the best fraction $\Phi(-z)$, for a real number $z$. This part is not
Gaussian; the next law is the Gaussian law with its mean and its variance. Below, $\varphi$ and
$\Phi$ are the standard Gaussian density and distribution function, $I = \varphi(z)/\Phi(-z)$ and
$v = 1 + zI - I^2$.

* `selectedVariance`: the number $v$, the variance of the standard Gaussian law conditioned on
  $[z, \infty)$.
* `gaussian_selected_moments`: the part of a Gaussian variable of mean $m$ and standard deviation
  $\sigma \ge 0$ at or above $m + \sigma z$ has mean $m + \sigma I$ and variance $\sigma^2 v$, and
  $0 < v < 1$.
* `refit_selected_converges`: with $\mu_{t+1} = \mu_t + \sigma_t I$ and
  $\sigma_{t+1} = \sqrt v\, \sigma_t$, one has $\sigma_t = \sigma_0 v^{t/2}$, and for
  $\sigma_0 \ge 0$ the means $\mu_t$ never decrease, never exceed $\mu_0 + \sigma_0 I/(1 - \sqrt v)$
  and tend to this number.
* `refit_selected_with_noise`: if an amount $s^2$ is added to the fitted variance at every round,
  $w_{t+1} = v w_t + s^2$ and $\mu_{t+1} = \mu_t + \sqrt{w_t}\, I$, then $w_t \to s^2/(1 - v)$, the
  steps tend to $I\sqrt{s^2/(1 - v)}$, and $\mu_t \to \infty$ when $s \ne 0$.
* `refit_selected_half`: for the best half, $z = 0$, $I = \sqrt{2/\pi}$, $v = 1 - 2/\pi$, and the
  coefficient $I/(1 - \sqrt v)$ of $\sigma_0$ lies between $2$ and $2.02$.

**Reading.** The fitted variance describes the kept samples, not what is still to be explored. It
shrinks by the factor $v$ at every round, so the steps form a geometric series, and even on a
reward that increases without bound the fitted means tend to a finite limit, determined by $\mu_0$,
$\sigma_0$ and $z$. The limit is about $\mu_0 + 2.50\, \sigma_0$ for the best quarter
($z \approx 0.674$, $I \approx 1.271$, $v \approx 0.242$), $\mu_0 + 2.75\, \sigma_0$ for $z = 1$
and $\mu_0 + 6.33\, \sigma_0$ for $z = 5$; the coefficient of $\sigma_0$ is finite for every $z$,
but larger than $z$, so that no bound holds for all $z$ (not formalized). When a fixed positive
amount is added to the fitted variance at every round, the steps have a positive limit and the
means tend to infinity. Nothing is claimed on finitely many samples, on rewards that do not
increase with $x$, on several dimensions, or on a step size for the fit.

## References

* J. J. Heckman, Sample Selection Bias as a Specification Error, Econometrica 47(1) (1979), 153-161
  (not read; unverified).
* R. Y. Rubinstein and D. P. Kroese, *The Cross-Entropy Method*, Springer, 2004 (not read;
  unverified).
* S. Vempala, Learning convex concepts from Gaussian distributions with PCA, 51st Annual IEEE
  Symposium on Foundations of Computer Science (FOCS 2010), 124-130, §1 and Lemma 4.8 (not read;
  unverified).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open MathlibExt.Probability.Causality.MissingData (inverseMillsRatio)

namespace Cslib.MachineLearning

/-- **Variance kept by selection.** For a real number $z$, with $\varphi$ and $\Phi$ the standard
Gaussian density and distribution function and $I = \varphi(z)/\Phi(-z)$,
$$v(z) = 1 + zI - I^2,$$
the variance of the standard Gaussian law conditioned on $[z, \infty)$.

Source: introduced here. Background: R. Y. Rubinstein and D. P. Kroese, *The Cross-Entropy Method*,
Springer, 2004 (not read; unverified). -/
noncomputable def selectedVariance (z : ℝ) : ℝ :=
  1 + z * inverseMillsRatio (-z) - inverseMillsRatio (-z) ^ 2

/-! ### The standard Gaussian density -/

-- The standard Gaussian density as an explicit function.
private theorem pdf_eq (x : ℝ) :
    gaussianPDFReal 0 1 x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) := by
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  congr 2
  ring

-- The derivative of `x ↦ -x φ(x)` is `(x² - 1) φ(x)`.
private theorem hasDerivAt_neg_mul_pdf (x : ℝ) :
    HasDerivAt (fun y ↦ -(y * gaussianPDFReal 0 1 y)) ((x ^ 2 - 1) * gaussianPDFReal 0 1 x)
      x := by
  have hfun : (fun y ↦ -(y * gaussianPDFReal 0 1 y)) =
      fun y ↦ -(y * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y ^ 2 / 2)))) := by
    funext y
    rw [pdf_eq]
  rw [hfun, pdf_eq]
  have he : HasDerivAt (fun y : ℝ ↦ Real.exp (-(y ^ 2 / 2)))
      (Real.exp (-(x ^ 2 / 2)) * (-x)) x := by
    have h : HasDerivAt (fun y : ℝ ↦ -(y ^ 2 / 2)) (-x) x := by
      have h0 := ((hasDerivAt_pow 2 x).div_const 2).neg
      convert h0 using 1
      simp only [Nat.cast_ofNat]
      ring
    exact h.exp
  have h := ((hasDerivAt_id x).mul (he.const_mul (Real.sqrt (2 * Real.pi))⁻¹)).neg
  convert h using 1
  · funext y
    rfl
  · simp only [id_eq]
    ring

-- `x φ(x) → 0` as `x → ∞`.
private theorem tendsto_mul_pdf : Tendsto (fun y ↦ y * gaussianPDFReal 0 1 y) atTop (𝓝 0) := by
  have hc : 0 < (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
  have hup : Tendsto (fun y : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * (2 * y⁻¹)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.const_mul 2).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with y hy
    rw [pdf_eq]
    positivity
  · filter_upwards [eventually_gt_atTop 0] with y hy
    rw [pdf_eq]
    have h1 : 1 + y ^ 2 / 2 ≤ Real.exp (y ^ 2 / 2) := by
      linarith [Real.add_one_le_exp (y ^ 2 / 2)]
    have h2 : y * Real.exp (-(y ^ 2 / 2)) ≤ 2 * y⁻¹ := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      have : y * y⁻¹ = 1 := mul_inv_cancel₀ hy.ne'
      nlinarith [sq_nonneg y, inv_pos.2 hy]
    calc y * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y ^ 2 / 2)))
        = (Real.sqrt (2 * Real.pi))⁻¹ * (y * Real.exp (-(y ^ 2 / 2))) := by ring
      _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (2 * y⁻¹) := mul_le_mul_of_nonneg_left h2 hc.le

-- A set integral against the standard Gaussian law is the integral of the density times the
-- function.
private theorem setIntegral_gaussian (s : Set ℝ) (hs : MeasurableSet s) (f : ℝ → ℝ) :
    ∫ x in s, f x ∂gaussianReal 0 1 = ∫ x in s, gaussianPDFReal 0 1 x * f x := by
  rw [← integral_indicator hs, integral_gaussianReal_eq_integral_smul one_ne_zero,
    ← integral_indicator hs]
  congr 1
  funext x
  by_cases hx : x ∈ s <;> simp [hx]

-- The function `x² - 1` is integrable against the standard Gaussian law.
private theorem integrable_sq_sub_one : Integrable (fun x : ℝ ↦ x ^ 2 - 1) (gaussianReal 0 1) := by
  have h2 : MemLp id 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  exact (h2.integrable_sq).sub (integrable_const 1)

-- `∫_z^∞ (x² - 1) φ(x) dx = z φ(z)`.
private theorem integral_Ioi_sq_sub_one (z : ℝ) :
    ∫ x in Set.Ioi z, (x ^ 2 - 1) ∂gaussianReal 0 1 = z * gaussianPDFReal 0 1 z := by
  rw [setIntegral_gaussian _ measurableSet_Ioi]
  have hint : IntegrableOn (fun x ↦ (x ^ 2 - 1) * gaussianPDFReal 0 1 x) (Set.Ioi z) := by
    have h := integrable_sq_sub_one
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
        (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at h
    refine (h.congr (ae_of_all _ fun x ↦ ?_)).integrableOn
    simp only [smul_eq_mul, gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 x)]
    ring
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (f := fun y ↦ -(y * gaussianPDFReal 0 1 y))
    (m := 0) (hasDerivAt_neg_mul_pdf z).continuousAt.continuousWithinAt
    (fun x _ ↦ hasDerivAt_neg_mul_pdf x) hint (by simpa using tendsto_mul_pdf.neg)
  rw [show (fun x ↦ gaussianPDFReal 0 1 x * (x ^ 2 - 1)) =
    fun x ↦ (x ^ 2 - 1) * gaussianPDFReal 0 1 x from funext fun x ↦ mul_comm _ _, h]
  ring

/-! ### The selected part of a standard Gaussian variable -/

-- The integral against a conditioned measure is the set integral divided by the mass.
private theorem integral_cond {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Set Ω)
    (f : Ω → ℝ) : ∫ ω, f ω ∂P[|S] = (P.real S)⁻¹ * ∫ ω in S, f ω ∂P := by
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    measureReal_def]

-- The moments of the part of a standard Gaussian variable above `z`.
private theorem std_selected {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {u : Ω → ℝ}
    (hu : HasLaw u (gaussianReal 0 1) P) (hum : Measurable u) (z : ℝ) :
    ∫ ω, u ω ∂P[|{ω | z ≤ u ω}] = inverseMillsRatio (-z) ∧
    ∫ ω, (u ω - inverseMillsRatio (-z)) ^ 2 ∂P[|{ω | z ≤ u ω}] = selectedVariance z ∧
    0 < selectedVariance z ∧ selectedVariance z < 1 := by
  have hP : IsProbabilityMeasure P := by
    constructor
    have h := congrArg (fun ν ↦ ν Set.univ) hu.map_eq
    simp only [Measure.map_apply_of_aemeasurable hu.aemeasurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ] at h
    exact h
  set S := {ω | z ≤ u ω} with hS
  have hSm : MeasurableSet S := hum measurableSet_Ici
  have hmass : P.real S = cdf (gaussianReal 0 1) (-z) := by
    have h := MathlibExt.Probability.Causality.MissingData.measureReal_selection_eq_cdf
      (c := -z) hu
    simpa only [neg_neg] using h
  have hpos : 0 < P.real S := by
    rw [hmass]
    exact (cdf_nonneg (gaussianReal 0 1) (-z - 1)).trans_lt
      (strictMono_cdf_gaussianReal 0 one_ne_zero (by linarith : -z - 1 < -z))
  have hS0 : P S ≠ 0 := by
    intro h
    rw [measureReal_def, h, ENNReal.toReal_zero] at hpos
    exact lt_irrefl _ hpos
  have hcondP : IsProbabilityMeasure (P[|S]) := cond_isProbabilityMeasure hS0
  -- the mean
  have hmean : ∫ ω, u ω ∂P[|S] = inverseMillsRatio (-z) := by
    have h := MathlibExt.Probability.Causality.MissingData.integral_cond_selectionError_eq
      (c := -z) hu hum
    simpa only [neg_neg] using h
  -- the second moment minus one
  have hsec : ∫ ω, (u ω ^ 2 - 1) ∂P[|S] = z * inverseMillsRatio (-z) := by
    have hmap : ∫ ω in S, (u ω ^ 2 - 1) ∂P = ∫ x in Set.Ici z, (x ^ 2 - 1) ∂gaussianReal 0 1 := by
      rw [← hu.map_eq, setIntegral_map measurableSet_Ici
        (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2 - 1) (P.map u)) hu.aemeasurable]
      rfl
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    rw [integral_cond, hmap, integral_Ici_eq_integral_Ioi, integral_Ioi_sq_sub_one, hmass,
      inverseMillsRatio_neg_eq_pdf_div_upperTail]
    ring
  -- integrability under the conditioned law
  have hu2 : MemLp u 2 P := hu.memLp (memLp_id_gaussianReal 2)
  have hint : ∀ f : Ω → ℝ, Integrable f P → Integrable f (P[|S]) := fun f hf ↦
    (hf.restrict).smul_measure (ENNReal.inv_ne_top.2 hS0)
  have hiu : Integrable u (P[|S]) := hint u (hu2.integrable one_le_two)
  have hiu2 : Integrable (fun ω ↦ u ω ^ 2) (P[|S]) := hint _ hu2.integrable_sq
  have hsq : ∫ ω, u ω ^ 2 ∂P[|S] = 1 + z * inverseMillsRatio (-z) := by
    have h : ∫ ω, (u ω ^ 2 - 1) ∂P[|S] = ∫ ω, u ω ^ 2 ∂P[|S] - 1 := by
      rw [integral_sub hiu2 (integrable_const (1 : ℝ)), integral_const, probReal_univ,
        smul_eq_mul, mul_one]
    linarith
  -- the selected part is not a point mass
  have hnot : ∀ c : ℝ, ¬ (∀ᵐ ω ∂P[|S], u ω = c) := by
    intro c hc
    have hnull : P {ω | u ω = c} = 0 := by
      have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
      have h := congrArg (fun ν ↦ ν {c}) hu.map_eq
      simp only [Measure.map_apply hum (measurableSet_singleton c)] at h
      rw [show {ω | u ω = c} = u ⁻¹' {c} from rfl, h, measure_singleton]
    have h0 : P[|S] {ω | u ω = c} = 0 := cond_absolutelyContinuous hnull
    have h1 : P[|S] {ω | u ω = c}ᶜ = 0 := by
      rw [ae_iff] at hc
      exact hc
    have := measure_union_le (μ := P[|S]) {ω | u ω = c} {ω | u ω = c}ᶜ
    rw [Set.union_compl_self, measure_univ, h0, h1, add_zero] at this
    exact absurd this (by norm_num)
  have hselS : ∀ᵐ ω ∂P[|S], ω ∈ S := ae_cond_mem hSm
  -- the mean is above the threshold
  have hIz : z < inverseMillsRatio (-z) := by
    have hge : 0 ≤ ∫ ω, (u ω - z) ∂P[|S] :=
      integral_nonneg_of_ae (hselS.mono fun ω h ↦ by
        change z ≤ u ω at h
        change (0 : ℝ) ≤ u ω - z
        linarith)
    have hval : ∫ ω, (u ω - z) ∂P[|S] = inverseMillsRatio (-z) - z := by
      rw [integral_sub hiu (integrable_const z), integral_const, probReal_univ, smul_eq_mul,
        one_mul, hmean]
    have hne : ∫ ω, (u ω - z) ∂P[|S] ≠ 0 := by
      intro h0
      have h := (integral_eq_zero_iff_of_nonneg_ae
        (hselS.mono fun ω h ↦ by
          change z ≤ u ω at h
          change (0 : ℝ) ≤ u ω - z
          linarith)
        (hiu.sub (integrable_const z))).1 h0
      exact hnot z (h.mono fun ω h ↦ by simpa [sub_eq_zero] using h)
    rw [hval] at hge hne
    exact lt_of_le_of_ne (by linarith) (fun h ↦ hne (by linarith))
  have hexp : (fun ω ↦ (u ω - inverseMillsRatio (-z)) ^ 2) = fun ω ↦
      u ω ^ 2 - 2 * inverseMillsRatio (-z) * u ω + inverseMillsRatio (-z) ^ 2 := by
    funext ω
    ring
  have h1 : ∫ ω, (u ω ^ 2 - 2 * inverseMillsRatio (-z) * u ω + inverseMillsRatio (-z) ^ 2)
      ∂P[|S] = ∫ ω, u ω ^ 2 ∂P[|S] - 2 * inverseMillsRatio (-z) * ∫ ω, u ω ∂P[|S] +
        inverseMillsRatio (-z) ^ 2 := by
    have ha : Integrable (fun ω ↦ u ω ^ 2 - 2 * inverseMillsRatio (-z) * u ω) (P[|S]) :=
      hiu2.sub (hiu.const_mul _)
    rw [integral_add ha (integrable_const _), integral_sub hiu2 (hiu.const_mul _),
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hvar : ∫ ω, (u ω - inverseMillsRatio (-z)) ^ 2 ∂P[|S] = selectedVariance z := by
    rw [hexp, h1, hsq, hmean, selectedVariance]
    ring
  have hpos' : 0 < selectedVariance z := by
    have hi2 : Integrable (fun ω ↦ (u ω - inverseMillsRatio (-z)) ^ 2) (P[|S]) := by
      rw [hexp]
      exact (hiu2.sub (hiu.const_mul _)).add (integrable_const _)
    have hge : 0 ≤ ∫ ω, (u ω - inverseMillsRatio (-z)) ^ 2 ∂P[|S] :=
      integral_nonneg fun ω ↦ sq_nonneg _
    have hne : ∫ ω, (u ω - inverseMillsRatio (-z)) ^ 2 ∂P[|S] ≠ 0 := by
      intro h0
      have h := (integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg _) hi2).1 h0
      exact hnot (inverseMillsRatio (-z)) (h.mono fun ω h ↦ by
        simpa [sub_eq_zero] using h)
    rw [hvar] at hge hne
    exact lt_of_le_of_ne hge (Ne.symm hne)
  have hI0 := MathlibExt.Probability.Causality.MissingData.inverseMillsRatio_pos (-z)
  refine ⟨hmean, hvar, hpos', ?_⟩
  rw [selectedVariance]
  nlinarith

/-! ### The theorems -/

/-- **For a Gaussian variable of mean $m$ and standard deviation $\sigma \ge 0$ and a real number
$z$, the part at or above $m + \sigma z$ has mean $m + \sigma I$ and variance $\sigma^2 v$, where
$I = \varphi(z)/\Phi(-z)$, $v = 1 + zI - I^2$ and $0 < v < 1$.** Let $X$ be a measurable real
random variable on a measure space with the law $\mathcal N(m, \sigma^2)$, $\sigma \ge 0$, the
variance $0$ meaning the point mass at $m$; let $z$ be real, $\varphi$ and $\Phi$ the standard
Gaussian density and distribution function, and $\mathbb E_S$ the mean under the law conditioned on
the event $S = \{X \ge m + \sigma z\}$, which has probability $\Phi(-z)$ for $\sigma > 0$ and $1$
for $\sigma = 0$. Then:

1. $\mathbb E_S[X] = m + \sigma I$;
2. $\mathbb E_S[(X - m - \sigma I)^2] = \sigma^2 v$;
3. $0 < v < 1$.

Source: derived here, except that item 1, the mean of the selected part, is the display of J. J.
Heckman, Sample Selection Bias as a Specification Error, Econometrica 47(1) (1979), 153-161 (not
read; unverified), and that the bound $v < 1$ of item 3 is the case of a half-line of the decrease
of the variance of the standard Gaussian law conditioned on a convex set: S. Vempala, Learning
convex concepts from Gaussian distributions with PCA, 51st Annual IEEE Symposium on Foundations of
Computer Science (FOCS 2010), 124-130, §1 and Lemma 4.8 (not read; unverified). Background: R. Y.
Rubinstein and D. P. Kroese, *The Cross-Entropy Method*, Springer, 2004 (not read; unverified). -/
theorem gaussian_selected_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {m σ : ℝ} (hσ : 0 ≤ σ) (hX : HasLaw X (gaussianReal m (σ ^ 2).toNNReal) P)
    (hXm : Measurable X) (z : ℝ) :
    ∫ ω, X ω ∂P[|{ω | m + σ * z ≤ X ω}] = m + σ * inverseMillsRatio (-z) ∧
    ∫ ω, (X ω - (m + σ * inverseMillsRatio (-z))) ^ 2 ∂P[|{ω | m + σ * z ≤ X ω}] =
      σ ^ 2 * selectedVariance z ∧
    0 < selectedVariance z ∧ selectedVariance z < 1 := by
  -- the bounds on the variance, from the standard Gaussian law
  have hstd := std_selected (P := gaussianReal 0 1) (u := id)
    ⟨measurable_id.aemeasurable, Measure.map_id⟩ measurable_id z
  have hP : IsProbabilityMeasure P := by
    constructor
    have h := congrArg (fun ν ↦ ν Set.univ) hX.map_eq
    simp only [Measure.map_apply hXm MeasurableSet.univ, Set.preimage_univ, measure_univ] at h
    exact h
  rcases hσ.eq_or_lt with h0 | hσ0
  · -- a point mass
    subst h0
    have hae : ∀ᵐ ω ∂P, X ω = m := by
      have h := hX.map_eq
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.toNNReal_zero,
        gaussianReal_zero_var] at h
      have h0 : ∀ᵐ x ∂(P.map X), x = m := by
        rw [h]
        exact (ae_dirac_iff (measurableSet_singleton m)).2 rfl
      exact ae_of_ae_map hXm.aemeasurable h0
    have hcae : ∀ᵐ ω ∂P[|{ω | m + 0 * z ≤ X ω}], X ω = m := cond_absolutelyContinuous.ae_le hae
    have hS1 : P {ω | m + 0 * z ≤ X ω} ≠ 0 := by
      intro h
      have hfull : ∀ᵐ ω ∂P, ω ∈ {ω | m + 0 * z ≤ X ω} := hae.mono fun ω h ↦ by
        change m + 0 * z ≤ X ω
        rw [h]
        simp
      rw [ae_iff] at hfull
      have := measure_union_le (μ := P) {ω | m + 0 * z ≤ X ω} {ω | m + 0 * z ≤ X ω}ᶜ
      rw [Set.union_compl_self, measure_univ, h] at this
      simp only [zero_add] at this
      have h2 : P {ω | m + 0 * z ≤ X ω}ᶜ = 0 := hfull
      rw [h2] at this
      exact absurd this (by norm_num)
    have hcp : IsProbabilityMeasure (P[|{ω | m + 0 * z ≤ X ω}]) := cond_isProbabilityMeasure hS1
    refine ⟨?_, ?_, hstd.2.2⟩
    · rw [integral_congr_ae hcae, integral_const, probReal_univ, smul_eq_mul, one_mul]
      ring
    · rw [integral_congr_ae (hcae.mono fun ω h ↦ by
        change (X ω - (m + 0 * inverseMillsRatio (-z))) ^ 2 = (fun _ ↦ (0 : ℝ)) ω
        rw [h]
        ring)]
      simp
  · -- standardize
    set u : Ω → ℝ := fun ω ↦ (X ω - m) / σ with hu_def
    have hum : Measurable u := (hXm.sub_const m).div_const σ
    have hu : HasLaw u (gaussianReal 0 1) P := by
      refine ⟨hum.aemeasurable, ?_⟩
      rw [show u = (fun x ↦ x / σ) ∘ (fun x ↦ x - m) ∘ X from rfl,
        ← Measure.map_map (by fun_prop) (by fun_prop), ← Measure.map_map (by fun_prop) hXm,
        hX.map_eq, gaussianReal_map_sub_const, gaussianReal_map_div_const, sub_self, zero_div]
      congr 1
      ext
      simp [Real.coe_toNNReal _ (sq_nonneg σ), hσ0.ne']
    have hset : {ω | m + σ * z ≤ X ω} = {ω | z ≤ u ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq, hu_def]
      rw [le_div_iff₀ hσ0]
      constructor <;> intro h <;> linarith
    have hXu : ∀ ω, X ω = m + σ * u ω := fun ω ↦ by
      simp only [hu_def]
      field_simp
      ring
    obtain ⟨hmean, hvar, hpos, hlt⟩ := std_selected hu hum z
    rw [hset]
    have hS0 : P {ω | z ≤ u ω} ≠ 0 := by
      intro h
      have hmass := MathlibExt.Probability.Causality.MissingData.measureReal_selection_eq_cdf
        (c := -z) hu
      simp only [neg_neg] at hmass
      rw [measureReal_def, h, ENNReal.toReal_zero] at hmass
      have := (cdf_nonneg (gaussianReal 0 1) (-z - 1)).trans_lt
        (strictMono_cdf_gaussianReal 0 one_ne_zero (by linarith : -z - 1 < -z))
      linarith
    have hcp : IsProbabilityMeasure (P[|{ω | z ≤ u ω}]) := cond_isProbabilityMeasure hS0
    have hu2 : MemLp u 2 P := hu.memLp (memLp_id_gaussianReal 2)
    have hiu : Integrable u (P[|{ω | z ≤ u ω}]) :=
      ((hu2.integrable one_le_two).restrict).smul_measure (ENNReal.inv_ne_top.2 hS0)
    have hiu2 : Integrable (fun ω ↦ (u ω - inverseMillsRatio (-z)) ^ 2)
        (P[|{ω | z ≤ u ω}]) := by
      have h := (hu2.sub (memLp_const (inverseMillsRatio (-z)))).integrable_sq
      exact (h.restrict).smul_measure (ENNReal.inv_ne_top.2 hS0)
    refine ⟨?_, ?_, hpos, hlt⟩
    · simp only [hXu]
      rw [integral_add (integrable_const m) (hiu.const_mul σ), integral_const, probReal_univ,
        smul_eq_mul, one_mul, integral_const_mul, hmean]
    · have hfun : (fun ω ↦ (X ω - (m + σ * inverseMillsRatio (-z))) ^ 2) =
          fun ω ↦ σ ^ 2 * (u ω - inverseMillsRatio (-z)) ^ 2 := by
        funext ω
        rw [hXu]
        ring
      rw [hfun, integral_const_mul, hvar]

/-- **Refitting mean and standard deviation to the part at or above $\mu_t + \sigma_t z$ gives
$\sigma_t = \sigma_0 v^{t/2}$ and $\mu_t = \mu_0 + \sigma_0 I\,(1 - v^{t/2})/(1 - \sqrt v)$; for
$\sigma_0 \ge 0$ the means never decrease and never exceed $\mu_0 + \sigma_0 I/(1 - \sqrt v)$, and
they tend to this number.** Let $z$ be real, $I = \varphi(z)/\Phi(-z)$ and $v = 1 + zI - I^2$, with
$\varphi$ and $\Phi$ the standard Gaussian density and distribution function, and let the real
sequences $\mu_t$ and $\sigma_t$ satisfy, for every $t \ge 0$,
$$\mu_{t+1} = \mu_t + \sigma_t I, \qquad \sigma_{t+1} = \sqrt v\, \sigma_t;$$
for $\sigma_0 \ge 0$ these are the mean and the standard deviation of the part of
$\mathcal N(\mu_t, \sigma_t^2)$ at or above $\mu_t + \sigma_t z$. Then:

1. $\sigma_t = \sigma_0 \sqrt v^{\,t}$ for every $t$;
2. $\mu_t = \mu_0 + \sigma_0 I\,(1 - \sqrt v^{\,t})/(1 - \sqrt v)$ for every $t$;
3. if $\sigma_0 \ge 0$, the sequence $\mu_t$ is nondecreasing and
   $\mu_t \le \mu_0 + \sigma_0 I/(1 - \sqrt v)$ for every $t$;
4. $\mu_t \to \mu_0 + \sigma_0 I/(1 - \sqrt v)$ as $t \to \infty$.

Source: derived here. Background: R. Y. Rubinstein and D. P. Kroese, *The Cross-Entropy Method*,
Springer, 2004 (not read; unverified). -/
theorem refit_selected_converges (z : ℝ) (μ σ : ℕ → ℝ)
    (hμ : ∀ t, μ (t + 1) = μ t + σ t * inverseMillsRatio (-z))
    (hσ : ∀ t, σ (t + 1) = Real.sqrt (selectedVariance z) * σ t) :
    (∀ t, σ t = σ 0 * Real.sqrt (selectedVariance z) ^ t) ∧
    (∀ t, μ t = μ 0 + σ 0 * inverseMillsRatio (-z) *
      (1 - Real.sqrt (selectedVariance z) ^ t) / (1 - Real.sqrt (selectedVariance z))) ∧
    (0 ≤ σ 0 → Monotone μ ∧ ∀ t, μ t ≤
      μ 0 + σ 0 * inverseMillsRatio (-z) / (1 - Real.sqrt (selectedVariance z))) ∧
    Tendsto μ atTop
      (𝓝 (μ 0 + σ 0 * inverseMillsRatio (-z) / (1 - Real.sqrt (selectedVariance z)))) := by
  have hstd := std_selected (P := gaussianReal 0 1) (u := id)
    ⟨measurable_id.aemeasurable, Measure.map_id⟩ measurable_id z
  set q := Real.sqrt (selectedVariance z) with hq
  set iz := inverseMillsRatio (-z) with hI
  have hq0 : 0 < q := Real.sqrt_pos.2 hstd.2.2.1
  have hq1 : q < 1 := (Real.sqrt_lt' one_pos).2 (by rw [one_pow]; exact hstd.2.2.2)
  have hI0 : 0 < iz := MathlibExt.Probability.Causality.MissingData.inverseMillsRatio_pos (-z)
  have hσt : ∀ t, σ t = σ 0 * q ^ t := fun t ↦ by
    have hrec : MathlibExt.AffineRecurrence.IsAffineRecurrence q 0 σ := fun k ↦ by
      rw [hσ, add_zero]
    rw [hrec.eq_pow_mul_add_geom_sum t, zero_mul, add_zero, mul_comm]
  have hμt : ∀ t, μ t = μ 0 + σ 0 * iz * (1 - q ^ t) / (1 - q) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [hμ, ih, hσt t]
      have : (1 : ℝ) - q ≠ 0 := by linarith
      field_simp
      ring
  refine ⟨hσt, hμt, fun h0 ↦ ⟨?_, fun t ↦ ?_⟩, ?_⟩
  · refine monotone_nat_of_le_succ fun t ↦ ?_
    rw [hμ, hσt t]
    have : 0 ≤ σ 0 * q ^ t * iz := by positivity
    linarith
  · rw [hμt t]
    have h1 : 0 ≤ σ 0 * iz := by positivity
    have h2 : 0 < 1 - q := by linarith
    rw [add_le_add_iff_left, div_le_div_iff_of_pos_right h2]
    have : 0 ≤ q ^ t := by positivity
    nlinarith
  · have hpow : Tendsto (fun t : ℕ ↦ q ^ t) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1
    have h := ((hpow.const_sub 1).const_mul (σ 0 * iz)).div_const (1 - q) |>.const_add (μ 0)
    simp only [sub_zero, mul_one] at h
    exact h.congr fun t ↦ by rw [hμt t]

/-- **If an amount $s^2$ is added to the fitted variance at every round, the variances tend to
$s^2/(1 - v)$, the steps of the mean tend to $I\sqrt{s^2/(1 - v)}$, and the means tend to infinity
when $s \ne 0$.** Let $z$ and $s$ be real, $I = \varphi(z)/\Phi(-z)$ and $v = 1 + zI - I^2$, with
$\varphi$ and $\Phi$ the standard Gaussian density and distribution function, and let the real
sequences $w_t$ and $\mu_t$ satisfy, for every $t \ge 0$,
$$w_{t+1} = v\, w_t + s^2, \qquad \mu_{t+1} = \mu_t + \sqrt{w_t}\, I,$$
with $\sqrt x = 0$ for $x < 0$. For $w_0 \ge 0$, $w_t$ is the variance at round $t$ when an
independent noise with the law $\mathcal N(0, s^2)$ is added to a variable with the fitted Gaussian
law. Then:

1. $w_t \to s^2/(1 - v)$;
2. $\mu_{t+1} - \mu_t \to I\sqrt{s^2/(1 - v)}$;
3. if $s \ne 0$, then $\mu_t \to \infty$.

Source: derived here. Background: R. Y. Rubinstein and D. P. Kroese, *The Cross-Entropy Method*,
Springer, 2004 (not read; unverified). -/
theorem refit_selected_with_noise (z s : ℝ) (μ w : ℕ → ℝ)
    (hw : ∀ t, w (t + 1) = selectedVariance z * w t + s ^ 2)
    (hμ : ∀ t, μ (t + 1) = μ t + Real.sqrt (w t) * inverseMillsRatio (-z)) :
    Tendsto w atTop (𝓝 (s ^ 2 / (1 - selectedVariance z))) ∧
    Tendsto (fun t ↦ μ (t + 1) - μ t) atTop
      (𝓝 (Real.sqrt (s ^ 2 / (1 - selectedVariance z)) * inverseMillsRatio (-z))) ∧
    (s ≠ 0 → Tendsto μ atTop atTop) := by
  have hstd := std_selected (P := gaussianReal 0 1) (u := id)
    ⟨measurable_id.aemeasurable, Measure.map_id⟩ measurable_id z
  have hv := hstd.2.2
  have hI0 : 0 < inverseMillsRatio (-z) :=
    MathlibExt.Probability.Causality.MissingData.inverseMillsRatio_pos (-z)
  have hlimw : Tendsto w atTop (𝓝 (s ^ 2 / (1 - selectedVariance z))) :=
    MathlibExt.AffineRecurrence.affine_tendsto_fixedPoint hw
      (abs_lt.2 ⟨by linarith, hv.2⟩)
  have hinc : Tendsto (fun t ↦ μ (t + 1) - μ t) atTop
      (𝓝 (Real.sqrt (s ^ 2 / (1 - selectedVariance z)) * inverseMillsRatio (-z))) := by
    have h := ((Real.continuous_sqrt.tendsto _).comp hlimw).mul_const (inverseMillsRatio (-z))
    exact h.congr fun t ↦ by simp only [Function.comp_apply, hμ]; ring
  refine ⟨hlimw, hinc, fun hs ↦ ?_⟩
  -- the increments are eventually at least half of their positive limit
  set c := Real.sqrt (s ^ 2 / (1 - selectedVariance z)) * inverseMillsRatio (-z) with hc
  have hc0 : 0 < c := by
    have : 0 < s ^ 2 / (1 - selectedVariance z) := div_pos (by positivity) (by linarith)
    exact mul_pos (Real.sqrt_pos.2 this) hI0
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hinc.eventually (lt_mem_nhds (half_lt_self hc0)))
  have hgrow : ∀ k, μ T + k * (c / 2) ≤ μ (T + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := hT (T + k) (by omega)
      rw [show T + (k + 1) = T + k + 1 by ring]
      push_cast
      linarith
  refine tendsto_atTop_atTop.2 fun b ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_gt ((b - μ T) / (c / 2))
  refine ⟨T + k, fun t ht ↦ ?_⟩
  have hmono : ∀ j, μ (T + k) + j * (c / 2) ≤ μ (T + k + j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have := hT (T + k + j) (by omega)
      rw [show T + k + (j + 1) = T + k + j + 1 by ring]
      push_cast
      linarith
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le ht
  have h1 := hgrow k
  have h2 := hmono j
  have hk' : b - μ T < k * (c / 2) := by
    rwa [div_lt_iff₀ (by linarith)] at hk
  have : (0 : ℝ) ≤ j * (c / 2) := by positivity
  linarith

/-- **For the best half, $z = 0$, one has $I = \sqrt{2/\pi}$ and $v = 1 - 2/\pi$, and the
coefficient $I/(1 - \sqrt v)$, the total movement of the refitted means in units of the first
standard deviation, lies strictly between $2$ and $2.02$.** With $\varphi$ and $\Phi$ the standard
Gaussian density and distribution function, $I = \varphi(0)/\Phi(0)$ and $v = 1 - I^2$:

1. $I = \sqrt{2/\pi}$;
2. $v = 1 - 2/\pi$;
3. $2 < I/(1 - \sqrt v) < 2.02$.

Source: derived here. Background: R. Y. Rubinstein and D. P. Kroese, *The Cross-Entropy Method*,
Springer, 2004 (not read; unverified). -/
theorem refit_selected_half :
    inverseMillsRatio 0 = Real.sqrt (2 / Real.pi) ∧ selectedVariance 0 = 1 - 2 / Real.pi ∧
    2 < inverseMillsRatio 0 / (1 - Real.sqrt (selectedVariance 0)) ∧
    inverseMillsRatio 0 / (1 - Real.sqrt (selectedVariance 0)) < 2.02 := by
  have hpi := Real.pi_pos
  have hpi1 := Real.pi_gt_d2
  have hpi2 := Real.pi_lt_d2
  set a := Real.sqrt (2 / Real.pi) with ha_def
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = 2 / Real.pi := Real.sq_sqrt (by positivity)
  have hI : inverseMillsRatio 0 = a := by
    rw [MathlibExt.Probability.Causality.MissingData.inverseMillsRatio, pdf_eq]
    have hcdf : cdf (gaussianReal 0 1) 0 = 1 / 2 := by
      have h := cdf_gaussianReal_neg 0
      rw [neg_zero] at h
      linarith
    rw [hcdf]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
      Real.exp_zero, mul_one]
    have hs : Real.sqrt (2 * Real.pi) * a = 2 := by
      rw [ha_def, ← Real.sqrt_mul (by positivity),
        show 2 * Real.pi * (2 / Real.pi) = 2 ^ 2 by field_simp, Real.sqrt_sq (by norm_num)]
    have hs0 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
    field_simp
    linarith
  have hv : selectedVariance 0 = 1 - 2 / Real.pi := by
    rw [selectedVariance, neg_zero, hI, ha2]
    ring
  have hv0 : 0 ≤ 1 - 2 / Real.pi := by
    rw [sub_nonneg, div_le_one hpi]
    linarith
  set b := Real.sqrt (selectedVariance 0) with hb_def
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hb2 : b ^ 2 = 1 - 2 / Real.pi := by rw [hb_def, hv, Real.sq_sqrt hv0]
  have hb1 : b < 1 := by
    have : b ^ 2 < 1 ^ 2 := by
      rw [hb2, one_pow]
      have : 0 < 2 / Real.pi := by positivity
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 zero_le_one this
  have hlow : 5 / (2 * Real.pi) < a := by
    refine Real.lt_sqrt_of_sq_lt ?_
    rw [div_pow, div_lt_div_iff₀ (by positivity) hpi]
    nlinarith
  have hup : a < 2.515 / Real.pi := by
    rw [ha_def, Real.sqrt_lt' (by positivity), div_pow, div_lt_div_iff₀ hpi (by positivity)]
    nlinarith
  have ha1 : a < 1 := by
    have : 2.515 / Real.pi < 1 := by
      rw [div_lt_one hpi]
      linarith
    linarith
  refine ⟨hI, hv, ?_, ?_⟩
  · rw [hI, lt_div_iff₀ (by linarith)]
    have h2 : 2 - a < 2 * b := by
      have : (2 - a) ^ 2 < (2 * b) ^ 2 := by
        have h10 : 10 * Real.pi⁻¹ < 4 * a := by
          have : 10 * Real.pi⁻¹ = 4 * (5 / (2 * Real.pi)) := by field_simp; ring
          linarith
        have e1 : (2 - a) ^ 2 = 4 - 4 * a + 2 * Real.pi⁻¹ := by
          rw [sub_sq, ha2]
          ring
        have e2 : (2 * b) ^ 2 = 4 - 8 * Real.pi⁻¹ := by
          rw [mul_pow, hb2]
          ring
        rw [e1, e2]
        linarith
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) this
    linarith
  · rw [hI, div_lt_iff₀ (by linarith)]
    have h2 : 2.02 * b < 2.02 - a := by
      have : (2.02 * b) ^ 2 < (2.02 - a) ^ 2 := by
        have hy : 0 < Real.pi⁻¹ := inv_pos.2 hpi
        have hup' : a < 2.515 * Real.pi⁻¹ := by rwa [div_eq_mul_inv] at hup
        have e1 : (2.02 - a) ^ 2 = 4.0804 - 4.04 * a + 2 * Real.pi⁻¹ := by
          rw [sub_sq, ha2]
          ring
        have e2 : (2.02 * b) ^ 2 = 4.0804 - 8.1608 * Real.pi⁻¹ := by
          rw [mul_pow, hb2]
          ring
        rw [e1, e2]
        linarith
      exact lt_of_pow_lt_pow_left₀ 2 (by linarith) this
    linarith

end Cslib.MachineLearning
