/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Order.Filter.Extr
public import Mathlib.Probability.HasLaw
public import Domains.Biology.Omics.LogNormalDispersionShrinkage

import MathlibExt.Probability.Distributions.Gamma
import MathlibExt.Probability.Distributions.NegativeBinomialMeasure
import MathlibExt.Probability.Distributions.NegativeBinomialMeasureVariance
import MathlibExt.Probability.Distributions.PoissonKernel

/-!
# Log-normal empirical-Bayes shrinkage of RNA-seq dispersion: the full procedure

Wu, Wang and Wu (2013) estimate the dispersion `φ_g` of each gene's negative binomial counts by
the mode of its conditional posterior under a log-normal prior, with the prior's location and
scale estimated from all genes. This file states the procedure with its inputs (a quantile
routine, crude log-dispersions, simulated pseudo-datasets) and proves
`log_normal_empirical_bayes_dispersion`, which records the hierarchy's marginal law, the
log-normal prior, the conditional log posterior up to a constant, the estimated hyperparameters,
and the existence and form of the posterior modes. The fixed-data results it uses live in
`Domains.Biology.Omics.LogNormalDispersionShrinkage`.

## Main definitions

* `expressionLaw μ φ`, `countLaw s μ φ`, `countMass ν φ y`: the Gamma expression law, its
  Poisson mixture and the negative binomial mass in mean and dispersion coordinates.
* `posteriorDensity`, `pseudoLogLikelihood`, `dispersionPenalty`: the normalized conditional
  posterior density of the dispersion and the two parts of its logarithm.
* `IsEmpiricalQuantile`, `robustVariance`, `samplingNoise`, `priorVarianceEstimate`,
  `pseudoExperiment`: the estimated prior location and variance with the simulated noise
  correction.
* `twoGroupWald`, `empiricalLocalFDR`: the downstream Wald statistic and local false discovery
  rate.

## Main results

* `log_normal_empirical_bayes_dispersion`: the conjunction of all of these clauses, for every
  outcome of the pseudo-datasets.

## Proof outline

* For `s, μ, φ > 0`, `countLaw s μ φ` is `negBinomialMeasure φ⁻¹ (μ s)`: its mass at `r` is the
  Poisson mass integrated against the Gamma law, which is
  `integral_poissonExposureLik_gammaMeasureOfMoments` once `expressionLaw μ φ` is written as
  `gammaMeasureOfMoments μ (φ μ²)`. The masses, mean and variance then come from the negative
  binomial law, and the Gamma moments from `gammaMeasureOfMoments`.
* `logNormalMeasure` is the image of `gaussianReal` under `exp`, so `log` maps it back, and
  `logNormalMeasure_eq_withDensity` gives its density.
* On positive dispersions the likelihood is positive and at most `1`, so likelihood times prior
  density is integrable with positive integral. Normalizing it gives a probability density, and
  its logarithm is Eq. (4.1) (`logPosteriorKernel_eq`), which is the pseudo log likelihood minus
  the penalty, up to a constant.
* The estimated prior variance is at least `0.01`, so it is a nonzero prior variance.
  `exists_isDispersionShrinkageEstimate` gives a mode for each gene with the plug-in means,
  `isDispersionShrinkageEstimate_iff_posterior_mode` makes it a maximizer of the posterior
  density, and `isDispersionShrinkageEstimate_zero_iff` identifies it for a gene with all counts
  zero.
* The remaining clauses unfold the definitions. Every clause holds for each outcome `ω`, so the
  almost-sure statement holds everywhere.

## References

* H. Wu, C. Wang and Z. Wu, *A new shrinkage estimator for dispersion improves differential
  expression detection in RNA-seq data*, Biostatistics 14 (2013), no. 2,
  doi:10.1093/biostatistics/kxs033, Sections 3–4.
-/

@[expose] public section

namespace WantedExt.Biology.LogNormalDispersionShrinkageWanted

open MeasureTheory ProbabilityTheory
open Domains.Biology.Omics.LogNormalDispersionShrinkage
open scoped BigOperators ENNReal NNReal

/-- Gamma biological expression, with mean `μ`, dispersion `φ`, shape `1 / φ`
and rate `1 / (μ * φ)`. Its probability interpretation requires `μ > 0` and `φ > 0`. -/
noncomputable def expressionLaw (μ φ : ℝ) : Measure ℝ :=
  gammaMeasure (1 / φ) (1 / (μ * φ))

/-- Mix Poisson counts of rate `s * θ` over the biological expression law.
The zero-mean branch permits plug-in estimates of zero. -/
noncomputable def countLaw (s μ φ : ℝ) : Measure ℕ :=
  if μ = 0 then poissonMeasure 0
  else (expressionLaw μ φ).bind fun θ => poissonMeasure (Real.toNNReal (s * θ))

/-- Negative-binomial mass in mean and dispersion coordinates; `ν = 0` gives
a point mass at zero when `φ > 0`. The exponent `y` is a natural-number power. -/
noncomputable def countMass (ν φ : ℝ) (y : ℕ) : ℝ :=
  Real.Gamma ((y : ℝ) + 1 / φ) / (Real.Gamma (1 / φ) * (y.factorial : ℝ)) *
    (1 / (1 + ν * φ)) ^ (1 / φ) * (ν * φ / (1 + ν * φ)) ^ y

/-- The posterior density of the dispersion: the log-normal prior density `logNormalPDFReal m v`
times the negative-binomial likelihood `nbLikelihood y ν`, divided by its integral over all
dispersions with respect to Lebesgue measure. -/
noncomputable def posteriorDensity {n : ℕ} (y : Fin n → ℕ) (ν : Fin n → ℝ)
    (m : ℝ) (v : ℝ≥0) (φ : ℝ) : ℝ :=
  logNormalPDFReal m v φ * nbLikelihood y ν φ /
    ∫ ψ, logNormalPDFReal m v ψ * nbLikelihood y ν ψ

/-- The pseudo log likelihood `∑ᵢ (log Γ(yᵢ + 1/φ) - log Γ(1/φ) - (yᵢ + 1/φ) log(1 + νᵢ φ) +
yᵢ log φ)`, the part of the negative-binomial log likelihood that depends on the dispersion
`φ`. -/
noncomputable def pseudoLogLikelihood {n : ℕ} (y : Fin n → ℕ) (ν : Fin n → ℝ)
    (φ : ℝ) : ℝ :=
  ∑ i, (Real.log (Real.Gamma ((y i : ℝ) + 1 / φ)) -
    Real.log (Real.Gamma (1 / φ)) -
    ((y i : ℝ) + 1 / φ) * Real.log (1 + ν i * φ) + (y i : ℝ) * Real.log φ)

/-- The penalty `(log φ - m)²/(2v) + log φ` for a posterior mode in dispersion coordinates. -/
noncomputable def dispersionPenalty (m : ℝ) (v : ℝ≥0) (φ : ℝ) : ℝ :=
  (Real.log φ - m) ^ 2 / (2 * (v : ℝ)) + Real.log φ

/-- Samples in a treatment group. -/
def groupSamples {n K : ℕ} (k : Fin n → Fin K) (a : Fin K) : Finset (Fin n) :=
  Finset.univ.filter fun i => k i = a

/-- `q` is an empirical `p`-quantile of the values `z₁, …, z_G`: at least `pG` of them are at
most `q`, and at least `(1 - p)G` of them are at least `q`. A quantile routine is an input: no
interpolation or tie-breaking convention is prescribed here. -/
noncomputable def IsEmpiricalQuantile {G : ℕ} (z : Fin G → ℝ) (p q : ℝ) : Prop := by
  classical
  exact p * G ≤ (Finset.univ.filter fun g => z g ≤ q).card ∧
    (1 - p) * G ≤ (Finset.univ.filter fun g => q ≤ z g).card

/-- The robust variance `((Q₃ - Q₁)/1.349)²`, where `Q₁` and `Q₃` are the empirical quartiles
given by the supplied quantile routine. -/
noncomputable def robustVariance {G : ℕ}
    (Q : (j : ℕ) → (Fin j → ℝ) → ℝ → ℝ) (z : Fin G → ℝ) : ℝ :=
  ((Q G z (3 / 4) - Q G z (1 / 4)) / 1.349) ^ 2

/-- Average the same robust variance over realized pseudo-datasets. The supplied
`crudeLog` computes crude method-of-moments log-dispersions on both real and simulated
counts; its formula is intentionally an input because it is not specified here. -/
noncomputable def samplingNoise {G n B : ℕ}
    (Q : (j : ℕ) → (Fin j → ℝ) → ℝ → ℝ)
    (crudeLog : (Fin G → Fin n → ℕ) → Fin G → ℝ)
    (pseudo : Fin B → Fin G → Fin n → ℕ) : ℝ :=
  (∑ b, robustVariance Q (crudeLog (pseudo b))) / B

/-- Subtract simulation noise from robust across-gene variation, with floor `0.01`.
Ordinary sample variance is not used. -/
noncomputable def priorVarianceEstimate {G : ℕ}
    (Q : (j : ℕ) → (Fin j → ℝ) → ℝ → ℝ) (z : Fin G → ℝ) (noise : ℝ) : ℝ≥0 :=
  Real.toNNReal (max (robustVariance Q z - noise) 0.01)

/-- An independent-count instance of simulation at common dispersion `exp m`.
The nonnegative pseudo-dataset means are supplied; no rule for choosing them is imposed. -/
noncomputable def pseudoExperiment {G n B : ℕ}
    (pseudoMeans : Fin B → Fin G → Fin n → ℝ≥0) (m : ℝ) :
    Measure (Fin B → Fin G → Fin n → ℕ) :=
  Measure.pi fun b => Measure.pi fun g => Measure.pi fun i =>
    countLaw 1 (pseudoMeans b g i) (Real.exp m)

/-- The estimated variance `(μ + φμ²)/N` of an arithmetic group mean of `N` counts when all
normalization factors are one. -/
noncomputable def unnormalizedMeanVariance (μ φ : ℝ) (N : ℕ) : ℝ :=
  (μ + φ * μ ^ 2) / N

/-- The two-group Wald statistic without normalization,
`(μ̂_a - μ̂_b)/sqrt((μ̂_a + dμ̂_a²)/N_a + (μ̂_b + dμ̂_b²)/N_b)`, where `μ̂_a` is the arithmetic mean
of the counts in group `a`, `N_a` its size and `d` the estimated dispersion. -/
noncomputable def twoGroupWald {n K : ℕ} (y : Fin n → ℕ)
    (k : Fin n → Fin K) (d : ℝ) (a b : Fin K) : ℝ :=
  waldStat (groupMeanHat y (fun _ => 1) k a) (groupMeanHat y (fun _ => 1) k b)
    (unnormalizedMeanVariance (groupMeanHat y (fun _ => 1) k a) d (groupSamples k a).card)
    (unnormalizedMeanVariance (groupMeanHat y (fun _ => 1) k b) d (groupSamples k b).card)

/-- Local false discovery rate from an empirically fitted null density `f₀`, overall
density `f`, and null fraction `π₀`; its interpretation requires `f t > 0`.
The fitting procedure and a significance threshold are supplied externally. -/
noncomputable def empiricalLocalFDR (π₀ : ℝ) (f₀ f : ℝ → ℝ) (t : ℝ) : ℝ :=
  π₀ * f₀ t / f t

/-! ### Proof of the theorem -/

-- The Gamma expression law is the Gamma law with mean `μ` and variance `φ μ²`.
private lemma expressionLaw_eq_gammaMeasureOfMoments {μ φ : ℝ} (hμ : 0 < μ) (hφ : 0 < φ) :
    expressionLaw μ φ = gammaMeasureOfMoments μ (φ * μ ^ 2) := by
  have hμ' := hμ.ne'
  have hφ' := hφ.ne'
  rw [expressionLaw, gammaMeasureOfMoments]
  congr 1 <;> field_simp

-- The Poisson rate `θ ↦ Po(s θ)` is a measurable kernel.
private lemma measurable_poissonRate (s : ℝ) :
    Measurable fun θ : ℝ => poissonMeasure (Real.toNNReal (s * θ)) :=
  measurable_poissonMeasure.comp (measurable_id'.const_mul s).real_toNNReal

-- The exposure-scaled Poisson mass is integrable against a Gamma law: on `θ ≥ 0` it is at most
-- `1`.
private lemma integrable_poissonExposureLik {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 ≤ s)
    (y : ℕ) :
    Integrable (MathlibExt.Biology.Omics.HierarchicalCount.poissonExposureLik s y)
      (gammaMeasure a b) := by
  have := isProbabilityMeasure_gammaMeasure ha hb
  have hc : Continuous (MathlibExt.Biology.Omics.HierarchicalCount.poissonExposureLik s y) := by
    unfold MathlibExt.Biology.Omics.HierarchicalCount.poissonExposureLik
    fun_prop
  refine Integrable.of_bound hc.aestronglyMeasurable 1 ?_
  filter_upwards [ae_nonneg_gammaMeasure a b] with θ hθ
  have hx : 0 ≤ s * θ := mul_nonneg hs hθ
  unfold MathlibExt.Biology.Omics.HierarchicalCount.poissonExposureLik
  rw [Real.norm_of_nonneg (by positivity)]
  calc Real.exp (-(s * θ)) * (s * θ) ^ y / (y.factorial : ℝ)
      = Real.exp (-(s * θ)) * ((s * θ) ^ y / (y.factorial : ℝ)) := by ring
    _ ≤ Real.exp (-(s * θ)) * Real.exp (s * θ) := by
      gcongr
      exact Real.pow_div_factorial_le_exp _ hx y
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

-- For `s ≥ 0`, `μ > 0` and `φ > 0` the count law is the negative binomial law with size `1 / φ`
-- and mean `μ s`.
private lemma countLaw_eq_negBinomialMeasure {s μ φ : ℝ} (hs : 0 ≤ s) (hμ : 0 < μ)
    (hφ : 0 < φ) : countLaw s μ φ = negBinomialMeasure φ⁻¹ (μ * s) := by
  have hv : 0 < φ * μ ^ 2 := by positivity
  rw [countLaw, ite_eq_right hμ.ne', expressionLaw_eq_gammaMeasureOfMoments hμ hφ]
  refine Measure.ext_of_singleton fun r => ?_
  rw [Measure.bind_apply (measurableSet_singleton r) (measurable_poissonRate s).aemeasurable,
    negBinomialMeasure_singleton,
    ← integral_poissonExposureLik_gammaMeasureOfMoments hφ hμ hs r]
  have hnn : ∀ᵐ θ ∂gammaMeasureOfMoments μ (φ * μ ^ 2), 0 ≤ θ := by
    rw [gammaMeasureOfMoments]
    exact ae_nonneg_gammaMeasure _ _
  have hint : Integrable (MathlibExt.Biology.Omics.HierarchicalCount.poissonExposureLik s r)
      (gammaMeasureOfMoments μ (φ * μ ^ 2)) := by
    rw [gammaMeasureOfMoments]
    exact integrable_poissonExposureLik (by positivity) (by positivity) hs r
  rw [ofReal_integral_eq_lintegral_ofReal hint (hnn.mono fun θ hθ => by
    have hx : 0 ≤ s * θ := mul_nonneg hs hθ
    simp only [Pi.zero_apply, MathlibExt.Biology.Omics.HierarchicalCount.poissonExposureLik]
    positivity)]
  refine lintegral_congr_ae (hnn.mono fun θ hθ => ?_)
  dsimp only
  rw [poissonMeasure_singleton, Real.coe_toNNReal _ (mul_nonneg hs hθ)]
  rfl

-- The count law is a probability measure for `s ≥ 0`, `μ ≥ 0` and `φ > 0`.
private lemma isProbabilityMeasure_countLaw {s μ φ : ℝ} (hs : 0 ≤ s) (hμ : 0 ≤ μ)
    (hφ : 0 < φ) : IsProbabilityMeasure (countLaw s μ φ) := by
  rcases hμ.eq_or_lt with h | h
  · rw [countLaw, ite_eq_left h.symm]
    infer_instance
  · rw [countLaw_eq_negBinomialMeasure hs h hφ]
    exact isProbabilityMeasure_negBinomialMeasure (inv_pos.2 hφ) (mul_nonneg h.le hs)

-- The per-count clauses of the theorem.
private lemma countLaw_clauses {s μ φ : ℝ} (hs : 0 < s) (hμ : 0 < μ) (hφ : 0 < φ) :
    IsProbabilityMeasure (countLaw s μ φ) ∧
      (∀ r : ℕ, (countLaw s μ φ).real {r} = countMass (μ * s) φ r) ∧
      (∫ r, (r : ℝ) ∂countLaw s μ φ) = μ * s ∧
      variance (fun r : ℕ => (r : ℝ)) (countLaw s μ φ) = μ * s + φ * (μ * s) ^ 2 ∧
      (∫ θ, θ ∂expressionLaw μ φ) = μ ∧
      variance (fun θ : ℝ => θ) (expressionLaw μ φ) / μ ^ 2 = φ := by
  have hθ : 0 < φ⁻¹ := inv_pos.2 hφ
  have hm : 0 ≤ μ * s := (mul_pos hμ hs).le
  have hv : 0 < φ * μ ^ 2 := by positivity
  rw [countLaw_eq_negBinomialMeasure hs.le hμ hφ, expressionLaw_eq_gammaMeasureOfMoments hμ hφ]
  refine ⟨isProbabilityMeasure_negBinomialMeasure hθ hm, fun r => ?_,
    integral_negBinomialMeasure hθ hm, ?_, integral_id_gammaMeasureOfMoments hμ hv, ?_⟩
  · rw [negBinomialMeasure_real_singleton hθ hm, negBinomialReal_inv_eq_gamma hφ hm, countMass,
      one_div φ]
  · rw [variance_natCast_negBinomialMeasure hθ hm, div_inv_eq_mul]
    ring
  · have h := variance_id_gammaMeasureOfMoments hμ hv
    change variance id _ / _ = _
    rw [h, mul_div_cancel_right₀ _ (pow_ne_zero 2 hμ.ne')]

-- The log-normal law is the image of the Gaussian law under `exp`, so `log` maps it back.
private lemma map_log_logNormalMeasure (m : ℝ) (v : ℝ≥0) :
    (logNormalMeasure m v).map Real.log = gaussianReal m v := by
  rw [logNormalMeasure, Measure.map_map Real.measurable_log Real.measurable_exp]
  have h : Real.log ∘ Real.exp = id := funext Real.log_exp
  rw [h, Measure.map_id]

-- The source's objective is the pseudo log likelihood minus the penalty, at every `φ`.
private lemma dispersionObjective_eq {n : ℕ} (m : ℝ) (v : ℝ≥0) (y : Fin n → ℕ)
    (ν : Fin n → ℝ) (φ : ℝ) :
    dispersionObjective m v y ν φ = pseudoLogLikelihood y ν φ - dispersionPenalty m v φ := by
  simp only [dispersionObjective, pseudoLogLikelihood, dispersionPenalty, one_div φ]
  ring

-- Likelihood times prior density is nonnegative, and at most the prior density.
private lemma posteriorKernel_nonneg {n : ℕ} {y : Fin n → ℕ} {ν : Fin n → ℝ}
    (hν : ∀ i, 0 ≤ ν i) (m : ℝ) (v : ℝ≥0) (ψ : ℝ) :
    0 ≤ logNormalPDFReal m v ψ * nbLikelihood y ν ψ := by
  rcases le_or_gt ψ 0 with h | h
  · rw [logNormalPDFReal_of_nonpos m v h, zero_mul]
  · exact mul_nonneg (logNormalPDFReal_nonneg m v ψ)
      (Finset.prod_nonneg fun i _ => negBinomialReal_nonneg (inv_pos.2 h) (hν i) (y i))

private lemma posteriorKernel_le {n : ℕ} {y : Fin n → ℕ} {ν : Fin n → ℝ}
    (hν : ∀ i, 0 ≤ ν i) (m : ℝ) (v : ℝ≥0) (ψ : ℝ) :
    logNormalPDFReal m v ψ * nbLikelihood y ν ψ ≤ logNormalPDFReal m v ψ := by
  rcases le_or_gt ψ 0 with h | h
  · rw [logNormalPDFReal_of_nonpos m v h, zero_mul]
  · exact mul_le_of_le_one_right (logNormalPDFReal_nonneg m v ψ) (nbLikelihood_le_one hν h)

private lemma integrable_logNormalPDFReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (logNormalPDFReal m v) := by
  refine ⟨(measurable_logNormalPDFReal m v).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (logNormalPDFReal_nonneg m v))]
  change ∫⁻ x, logNormalPDF m v x < ⊤
  rw [lintegral_logNormalPDF_eq_one m hv]
  exact ENNReal.one_lt_top

private lemma integrable_posteriorKernel {n : ℕ} {y : Fin n → ℕ} {ν : Fin n → ℝ}
    (hν : ∀ i, 0 ≤ ν i) (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable fun ψ => logNormalPDFReal m v ψ * nbLikelihood y ν ψ :=
  (integrable_logNormalPDFReal m hv).mono'
    ((measurable_logNormalPDFReal m v).mul (measurable_nbLikelihood y ν)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ψ => by
      rw [Real.norm_of_nonneg (posteriorKernel_nonneg hν m v ψ)]
      exact posteriorKernel_le hν m v ψ)

-- The normalizing integral is positive: the integrand is positive on `(0, ∞)`.
private lemma posteriorNormalizer_pos {n : ℕ} {y : Fin n → ℕ} {ν : Fin n → ℝ}
    (hν : ∀ i, 0 ≤ ν i) (hy : ∀ i, ν i = 0 → y i = 0) (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    0 < ∫ ψ, logNormalPDFReal m v ψ * nbLikelihood y ν ψ := by
  rw [integral_pos_iff_support_of_nonneg (fun ψ => posteriorKernel_nonneg hν m v ψ)
    (integrable_posteriorKernel hν m hv)]
  refine lt_of_lt_of_le ?_ (measure_mono (s := Set.Ioi (0 : ℝ)) fun ψ (hψ : 0 < ψ) => ?_)
  · rw [Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  · exact Function.mem_support.2
      (mul_pos (logNormalPDFReal_pos m hv hψ) (nbLikelihood_pos hν hy hψ)).ne'

private lemma isProbabilityMeasure_posteriorDensity {n : ℕ} {y : Fin n → ℕ} {ν : Fin n → ℝ}
    (hν : ∀ i, 0 ≤ ν i) (hy : ∀ i, ν i = 0 → y i = 0) (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    IsProbabilityMeasure
      (volume.withDensity fun ψ => ENNReal.ofReal (posteriorDensity y ν m v ψ)) := by
  have hZ := posteriorNormalizer_pos hν hy m hv
  set Z := ∫ ψ, logNormalPDFReal m v ψ * nbLikelihood y ν ψ with hZdef
  have hdens : ∀ ψ, ENNReal.ofReal (posteriorDensity y ν m v ψ) =
      ENNReal.ofReal Z⁻¹ * ENNReal.ofReal (logNormalPDFReal m v ψ * nbLikelihood y ν ψ) := by
    intro ψ
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hZ.le), inv_mul_eq_div]
    rfl
  have hmeas : Measurable fun ψ => ENNReal.ofReal (logNormalPDFReal m v ψ * nbLikelihood y ν ψ) :=
    ((measurable_logNormalPDFReal m v).mul (measurable_nbLikelihood y ν)).ennreal_ofReal
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp_rw [hdens]
  rw [lintegral_const_mul _ hmeas,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_posteriorKernel hν m hv)
      (Filter.Eventually.of_forall fun ψ => posteriorKernel_nonneg hν m v ψ),
    ← hZdef, ← ENNReal.ofReal_mul (inv_nonneg.2 hZ.le), inv_mul_cancel₀ hZ.ne',
    ENNReal.ofReal_one]

-- Eq. (4.1): on positive dispersions the log posterior density is the pseudo log likelihood
-- minus the penalty, up to a constant.
private lemma log_posteriorDensity {n : ℕ} {y : Fin n → ℕ} {ν : Fin n → ℝ}
    (hν : ∀ i, 0 ≤ ν i) (hy : ∀ i, ν i = 0 → y i = 0) (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {ψ : ℝ} (hψ : 0 < ψ) :
    Real.log (posteriorDensity y ν m v ψ) =
      pseudoLogLikelihood y ν ψ - dispersionPenalty m v ψ +
        (kernelConstant v y ν -
          Real.log (∫ ψ, logNormalPDFReal m v ψ * nbLikelihood y ν ψ)) := by
  have hZ := posteriorNormalizer_pos hν hy m hv
  have hk := logPosteriorKernel_eq (m₀ := m) hv hν hy hψ
  rw [logPosteriorKernel] at hk
  rw [posteriorDensity, Real.log_div
      (mul_pos (logNormalPDFReal_pos m hv hψ) (nbLikelihood_pos hν hy hψ)).ne' hZ.ne',
    mul_comm (logNormalPDFReal m v ψ), hk, dispersionObjective_eq]
  ring

-- A maximizer of likelihood times prior density maximizes the normalized density.
private lemma posteriorDensity_le {n : ℕ} {y : Fin n → ℕ} {ν : Fin n → ℝ}
    (hν : ∀ i, 0 ≤ ν i) {m : ℝ} {v : ℝ≥0} {φ ψ : ℝ}
    (h : nbLikelihood y ν ψ * logNormalPDFReal m v ψ ≤
      nbLikelihood y ν φ * logNormalPDFReal m v φ) :
    posteriorDensity y ν m v ψ ≤ posteriorDensity y ν m v φ := by
  unfold posteriorDensity
  rw [mul_comm (logNormalPDFReal m v ψ), mul_comm (logNormalPDFReal m v φ)]
  exact div_le_div_of_nonneg_right h
    (integral_nonneg fun ψ => posteriorKernel_nonneg hν m v ψ)

/-- Log-normal empirical-Bayes dispersion shrinkage for independent RNA-seq counts.
The Gamma law is parameterized by shape and rate, the log-normal prior has positive
variance, sample factors, biological means and dispersions are positive, and each
treatment group is nonempty. Finitely many genes and a positive number of pseudo-datasets are used.

The statement records the negative-binomial marginal law, biological squared coefficient
of variation, log-normal density, conditional log posterior up to a dispersion-independent
constant, and existence of positive plug-in posterior modes with the equivalent penalty.
The prior location is the empirical median of supplied crude method-of-moments log-dispersions;
the robust variance subtracts the same IQR statistic averaged over pseudo-datasets drawn
from `pseudoExperiment`, which uses common dispersion `exp mHat` and supplied nonnegative
means. `hpseudo` ties the pseudo-dataset random variable to this law; the noise correction
and modes are asserted almost surely. This is an independent-count simulation instance rather
than a prescribed simulation
recipe. Quantile conventions and the crude estimator are supplied inputs.

The qualitative low-count motivation is represented by the exact zero-count instance:
a gene with all counts zero has posterior mode `exp (mHat - vHat)`. No quantitative comparison
between distinct positive-count genes is asserted. The last clauses record the two-group
Wald formula and the empirical-null local FDR definition, without imposing a normal null.

The proof uses neither `_hB`, `_hgroups`, the law hypothesis `_hpseudo` (`hpseudo` above) nor
the instance `_hP`: with `x / 0 = 0` the clauses that divide by `B` or by a group size hold when
it is `0`, and every clause holds for each `ω`, not only almost surely.

Source: H. Wu, C. Wang and Z. Wu, "A new shrinkage estimator for dispersion improves
differential expression detection in RNA-seq data", Biostatistics (2013), Sections 3–4,
especially Eq. (4.1), https://doi.org/10.1093/biostatistics/kxs033. -/
theorem log_normal_empirical_bayes_dispersion
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [_hP : IsProbabilityMeasure P]
    (G n K B : ℕ) (hG : 0 < G) (_hB : 0 < B)
    (y : Fin G → Fin n → ℕ) (s : Fin n → ℝ) (k : Fin n → Fin K)
    (hs : ∀ i, 0 < s i) (_hgroups : ∀ a, (groupSamples k a).Nonempty)
    (μ : Fin G → Fin K → ℝ) (φ : Fin G → ℝ)
    (hμ : ∀ g a, 0 < μ g a) (hφ : ∀ g, 0 < φ g)
    (m₀ : ℝ) (v₀ : ℝ≥0) (hv₀ : 0 < v₀)
    (Q : (j : ℕ) → (Fin j → ℝ) → ℝ → ℝ)
    (hQ : ∀ (j : ℕ) (z : Fin j → ℝ) (p : ℝ),
      0 < j → 0 < p → p < 1 → IsEmpiricalQuantile z p (Q j z p))
    (crudeLog : (Fin G → Fin n → ℕ) → Fin G → ℝ)
    (pseudoMeans : Fin B → Fin G → Fin n → ℝ≥0)
    (pseudo : Ω → Fin B → Fin G → Fin n → ℕ)
    (_hpseudo : HasLaw pseudo (pseudoExperiment pseudoMeans (Q G (crudeLog y) (1 / 2))) P) :
    ∀ᵐ ω ∂P,
    let z := crudeLog y
    let mHat := Q G z (1 / 2)
    let noise := samplingNoise Q crudeLog (pseudo ω)
    let vHat := priorVarianceEstimate Q z noise
    (∀ g i,
      IsProbabilityMeasure (countLaw (s i) (μ g (k i)) (φ g)) ∧
      (∀ r : ℕ, (countLaw (s i) (μ g (k i)) (φ g)).real {r} =
        countMass (μ g (k i) * s i) (φ g) r) ∧
      (∫ r, (r : ℝ) ∂countLaw (s i) (μ g (k i)) (φ g)) = μ g (k i) * s i ∧
      variance (fun r : ℕ => (r : ℝ)) (countLaw (s i) (μ g (k i)) (φ g)) =
        μ g (k i) * s i + φ g * (μ g (k i) * s i) ^ 2 ∧
      (∫ θ, θ ∂expressionLaw (μ g (k i)) (φ g)) = μ g (k i) ∧
      variance (fun θ : ℝ => θ) (expressionLaw (μ g (k i)) (φ g)) /
        (μ g (k i)) ^ 2 = φ g) ∧
    (logNormalMeasure m₀ v₀).map Real.log = gaussianReal m₀ v₀ ∧
    logNormalMeasure m₀ v₀ = volume.withDensity
      (fun ψ => ENNReal.ofReal (logNormalPDFReal m₀ v₀ ψ)) ∧
    IsEmpiricalQuantile z (1 / 2) mHat ∧
    (vHat : ℝ) = max (((Q G z (3 / 4) - Q G z (1 / 4)) / 1.349) ^ 2 -
      (∑ b, robustVariance Q (crudeLog (pseudo ω b))) / B) 0.01 ∧
    IsProbabilityMeasure (pseudoExperiment pseudoMeans mHat) ∧
    (∀ (r : Fin n → ℕ) (ν : Fin n → ℝ),
      (∀ i, 0 ≤ ν i) → (∀ i, r i ≠ 0 → 0 < ν i) →
      IsProbabilityMeasure (volume.withDensity
        (fun ψ => ENNReal.ofReal (posteriorDensity r ν m₀ v₀ ψ))) ∧
      ∃ C : ℝ, ∀ ψ, 0 < ψ →
        Real.log (posteriorDensity r ν m₀ v₀ ψ) =
          pseudoLogLikelihood r ν ψ - dispersionPenalty m₀ v₀ ψ + C) ∧
    (∃ φMode : Fin G → ℝ, ∀ g,
      0 < φMode g ∧
      IsMaxOn (posteriorDensity (y g) (nuHat (y g) s k) mHat vHat)
        (Set.Ioi 0) (φMode g) ∧
      IsMaxOn (fun ψ => pseudoLogLikelihood (y g) (nuHat (y g) s k) ψ -
        dispersionPenalty mHat vHat ψ) (Set.Ioi 0) (φMode g) ∧
      ((∀ i, y g i = 0) → φMode g = Real.exp (mHat - (vHat : ℝ))) ∧
      (∀ (a b : Fin K), a ≠ b → (∀ i, s i = 1) →
        twoGroupWald (y g) k (φMode g) a b =
          (groupMeanHat (y g) s k a - groupMeanHat (y g) s k b) /
            Real.sqrt ((groupMeanHat (y g) s k a +
              φMode g * groupMeanHat (y g) s k a ^ 2) / (groupSamples k a).card +
              (groupMeanHat (y g) s k b +
              φMode g * groupMeanHat (y g) s k b ^ 2) / (groupSamples k b).card)) ∧
      (∀ (a b : Fin K) (π₀ : ℝ) (f₀ f : ℝ → ℝ),
        empiricalLocalFDR π₀ f₀ f (twoGroupWald (y g) k (φMode g) a b) =
          π₀ * f₀ (twoGroupWald (y g) k (φMode g) a b) /
            f (twoGroupWald (y g) k (φMode g) a b))) := by
  have hv₀' : v₀ ≠ 0 := hv₀.ne'
  refine Filter.Eventually.of_forall fun ω => ?_
  intro z mHat noise vHat
  have hvHat : (vHat : ℝ) = max (robustVariance Q z - noise) 0.01 :=
    Real.coe_toNNReal _ (le_max_of_le_right (by norm_num))
  have hvHat0 : vHat ≠ 0 := by
    have hpos : 0 < (vHat : ℝ) := by
      rw [hvHat]
      exact lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    exact (NNReal.coe_pos.1 hpos).ne'
  have hpseudoProb : ∀ b g i,
      IsProbabilityMeasure (countLaw 1 (pseudoMeans b g i) (Real.exp mHat)) := fun b g i =>
    isProbabilityMeasure_countLaw zero_le_one (NNReal.coe_nonneg _) (Real.exp_pos _)
  have hνg : ∀ g, ∀ i, 0 ≤ nuHat (y g) s k i := fun g i =>
    mul_nonneg (groupMeanHat_nonneg (y g) hs k _) (hs i).le
  have hyg : ∀ g, ∀ i, nuHat (y g) s k i = 0 → y g i = 0 := fun g => nuHat_eq_zero_imp (y g) hs k
  have hex : ∀ g, ∃ φ, IsDispersionShrinkageEstimate mHat vHat (y g) (nuHat (y g) s k) φ :=
    fun g => exists_isDispersionShrinkageEstimate mHat hvHat0 (hνg g) (hyg g)
  choose φMode hφMode using hex
  refine ⟨fun g i => countLaw_clauses (hs i) (hμ g (k i)) (hφ g), map_log_logNormalMeasure m₀ v₀,
    logNormalMeasure_eq_withDensity m₀ hv₀', hQ G z (1 / 2) hG (by norm_num) (by norm_num),
    hvHat, by unfold pseudoExperiment; infer_instance, fun r ν hν hr => ?_, φMode, fun g => ?_⟩
  · have hy : ∀ i, ν i = 0 → r i = 0 := fun i h =>
      Classical.byContradiction fun hri => (hr i hri).ne' h
    exact ⟨isProbabilityMeasure_posteriorDensity hν hy m₀ hv₀', _,
      fun ψ hψ => log_posteriorDensity hν hy m₀ hv₀' hψ⟩
  · have hmode := (isDispersionShrinkageEstimate_iff_posterior_mode hvHat0 (hνg g) (hyg g)).1
      (hφMode g)
    refine ⟨(hφMode g).1, isMaxOn_iff.2 fun ψ _ => posteriorDensity_le (hνg g) (hmode.2 ψ),
      isMaxOn_iff.2 fun ψ hψ => ?_, fun hy0 => ?_, fun a b _ hs1 => ?_, fun _ _ _ _ _ => rfl⟩
    · rw [← dispersionObjective_eq, ← dispersionObjective_eq]
      exact (hφMode g).2 ψ hψ
    · exact (isDispersionShrinkageEstimate_zero_iff hvHat0 hy0 (nuHat_of_zero hy0 s k)).1
        (hφMode g)
    · rw [show s = fun _ => 1 from funext hs1]
      rfl

end WantedExt.Biology.LogNormalDispersionShrinkageWanted
