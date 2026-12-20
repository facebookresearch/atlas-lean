/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.ChiSquareCriticalValue
public import Mathlib.Probability.Distributions.Beta
import MathlibExt.Probability.CdfContinuityPoints
import MathlibExt.Probability.DirichletProcess

/-!
# Likelihood-ratio tests between nested finite mixtures

A finite mixture with `K` classes, class proportions `w k` and class parameters `θ k` gives an
observation `x` the likelihood `∑ k, w k * f (θ k) x` (`mixtureLik`), and independent
observations `x₁, …, xₙ` the log-likelihood `∑ h, log (mixtureLik w f θ x_h)` (`mixtureLogLik`).
Adding a class with proportion `0` leaves the mixture unchanged, which nests a mixture with `K`
classes in mixtures with `K + 1` classes. A continuous mixing law `μ` on `ℝ` is discretized into
`K` classes of equal probability, each represented by its median, the quantile of level
`(2k + 1) / (2K)` of `μ` (`classMedian`).

The likelihood-ratio statistic of a null model with maximized log-likelihood `ℓ₀` against an
alternative with maximized log-likelihood `ℓ₁` is `2Δℓ = 2 (ℓ₁ - ℓ₀)` (`lrtStatistic`), and the
chi-square test with `df` degrees of freedom at level `α` rejects the null when `2Δℓ` exceeds
the upper critical value `c_{df,α}` of `χ²_df` (`ChiSquareLRTRejects`). When every null
parameter has an alternative parameter with the same log-likelihood, the suprema of the two
log-likelihoods satisfy `ℓ₀ ≤ ℓ₁`, so `2Δℓ ≥ 0`.

## Main results

* `mixtureLik_snoc_zero`, `mixtureLogLik_snoc_zero`: a class with proportion `0` changes
  nothing.
* `mixtureLik_of_forall_eq`: a mixture whose classes share one parameter.
* `mixtureLik_mem_Icc`, `mixtureLogLik_nonpos`: with proportions summing to at most `1` and
  component likelihoods in `[0, 1]`, the mixture likelihood is in `[0, 1]` and the
  log-likelihood is at most `0`.
* `sSup_image_le_sSup_image_of_nested`, `lrtStatistic_nonneg_of_nested`: nesting gives
  `ℓ₀ ≤ ℓ₁` and `2Δℓ ≥ 0`.
* `chiSquareLRTRejects_two_iff`: with two degrees of freedom the test rejects at level `α`
  exactly when `exp (ℓ₀ - ℓ₁) < α`.
* `cdfQuantile_mem_Icc_of_ae_mem_Icc`, `classMedian_betaMeasure_mem_Icc`: class medians of a
  law carried by `[a, b]` lie in `[a, b]`; for a beta law, in `[0, 1]`.
* `cdf_classMedian`, `cdf_classMedian_betaMeasure`: a class median has cumulative probability
  `(2k + 1) / (2K)` when the cumulative distribution function is continuous.

## References

* S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect
  Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection of
  Adaptive Molecular Evolution Under Models of Codon Substitution", Table 1, and Protocol, "Site
  Models With Heterogeneous ω Across Sites".
-/

open MeasureTheory ProbabilityTheory Set Real Finset

namespace MathlibExt.Probability.Statistics.NestedMixtureLRT

@[expose] public section

noncomputable section

variable {Θ X : Type*} {K : ℕ}

/-- **Finite mixture likelihood.** For $K$ classes with proportions $w_k$, a family of component
likelihoods $f(\theta, x)$ and class parameters $\theta_k$, the likelihood of an observation $x$
is $\sum_{k} w_k f(\theta_k, x)$. No sign or normalization condition is imposed on the $w_k$.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect
Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection of
Adaptive Molecular Evolution Under Models of Codon Substitution", third paragraph (site models treat
$\omega$ at a site as a random variable from a statistical distribution), and Table 1 (site
classes). -/
def mixtureLik (w : Fin K → ℝ) (f : Θ → X → ℝ) (θ : Fin K → Θ) (x : X) : ℝ :=
  ∑ k, w k * f (θ k) x

/-- **Log-likelihood of a finite mixture.** For independent observations $x_1, \dots, x_n$, the
log-likelihood of the finite mixture with proportions $w_k$, component likelihoods $f$ and class
parameters $\theta_k$ is $\ell = \sum_{h} \log \bigl(\sum_k w_k f(\theta_k, x_h)\bigr)$ (Lean's
`Real.log`, with $\log 0 = 0$ and $\log x = \log |x|$).

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect
Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection of
Adaptive Molecular Evolution Under Models of Codon Substitution", third paragraph, and Protocol,
"Site Models With Heterogeneous ω Across Sites" (log-likelihood values of the site models). -/
def mixtureLogLik {n : ℕ} (w : Fin K → ℝ) (f : Θ → X → ℝ) (θ : Fin K → Θ) (xs : Fin n → X) :
    ℝ :=
  ∑ h, Real.log (mixtureLik w f θ (xs h))

/-- **A class with proportion zero leaves a mixture unchanged.** For proportions
$w_0, \dots, w_{K-1}$, class parameters $\theta_0, \dots, \theta_{K-1}$, any further parameter
$\theta'$ and any observation $x$, the mixture with the extra class $(0, \theta')$ has the same
likelihood: $\sum_{k < K} w_k f(\theta_k, x) + 0 \cdot f(\theta', x)$.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect
Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection of
Adaptive Molecular Evolution Under Models of Codon Substitution", Table 1 (M2a adds a class to M1a,
M8 adds a class to M7). -/
theorem mixtureLik_snoc_zero (w : Fin K → ℝ) (f : Θ → X → ℝ) (θ : Fin K → Θ) (θ' : Θ)
    (x : X) :
    mixtureLik (Fin.snoc (α := fun _ => ℝ) w 0) f (Fin.snoc (α := fun _ => Θ) θ θ') x =
      mixtureLik w f θ x := by
  simp [mixtureLik, Fin.sum_univ_castSucc]

/-- **A class with proportion zero leaves a mixture log-likelihood unchanged.** For every sample
$x_1, \dots, x_n$, adding a class with proportion $0$ and any parameter $\theta'$ to a finite
mixture does not change its log-likelihood.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect
Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection of
Adaptive Molecular Evolution Under Models of Codon Substitution", Table 1 (M2a adds a class to M1a,
M8 adds a class to M7). -/
theorem mixtureLogLik_snoc_zero {n : ℕ} (w : Fin K → ℝ) (f : Θ → X → ℝ) (θ : Fin K → Θ)
    (θ' : Θ) (xs : Fin n → X) :
    mixtureLogLik (Fin.snoc (α := fun _ => ℝ) w 0) f (Fin.snoc (α := fun _ => Θ) θ θ') xs =
      mixtureLogLik w f θ xs := by
  simp only [mixtureLogLik, mixtureLik_snoc_zero]

/-- **A mixture of classes with one parameter.** If every class parameter equals $\theta_0$,
the mixture likelihood is $(\sum_k w_k) f(\theta_0, x)$.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect
Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, Protocol, "Site Models
With Heterogeneous ω Across Sites" (the one-ratio model M0 compared with M1a). -/
theorem mixtureLik_of_forall_eq {w : Fin K → ℝ} {f : Θ → X → ℝ} {θ : Fin K → Θ} {θ₀ : Θ}
    (hθ : ∀ k, θ k = θ₀) (x : X) : mixtureLik w f θ x = (∑ k, w k) * f θ₀ x := by
  simp only [mixtureLik, hθ, Finset.sum_mul]

/-- **A mixture of probabilities is a probability.** If the proportions are nonnegative with
$\sum_k w_k \le 1$ and every component likelihood $f(\theta_k, x)$ lies in $[0, 1]$, then the
mixture likelihood of $x$ lies in $[0, 1]$.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect
Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection of
Adaptive Molecular Evolution Under Models of Codon Substitution", Table 1 (class proportions $p_k$).
-/
theorem mixtureLik_mem_Icc {w : Fin K → ℝ} {f : Θ → X → ℝ} {θ : Fin K → Θ} {x : X}
    (hw : ∀ k, 0 ≤ w k) (hsum : ∑ k, w k ≤ 1) (hf : ∀ k, f (θ k) x ∈ Icc (0 : ℝ) 1) :
    mixtureLik w f θ x ∈ Icc (0 : ℝ) 1 := by
  refine ⟨Finset.sum_nonneg fun k _ => mul_nonneg (hw k) (hf k).1, ?_⟩
  calc mixtureLik w f θ x ≤ ∑ k, w k :=
        Finset.sum_le_sum fun k _ => mul_le_of_le_one_right (hw k) (hf k).2
    _ ≤ 1 := hsum

/-- **The log-likelihood of a mixture of probabilities is nonpositive.** If the proportions are
nonnegative with $\sum_k w_k \le 1$ and every component likelihood $f(\theta_k, x_h)$ of every
observation lies in $[0, 1]$, then the mixture log-likelihood of $x_1, \dots, x_n$ is at most
$0$.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect
Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, Protocol, "Site Models
With Heterogeneous ω Across Sites", Table 3 (negative log-likelihood values). -/
theorem mixtureLogLik_nonpos {n : ℕ} {w : Fin K → ℝ} {f : Θ → X → ℝ} {θ : Fin K → Θ}
    {xs : Fin n → X} (hw : ∀ k, 0 ≤ w k) (hsum : ∑ k, w k ≤ 1)
    (hf : ∀ h k, f (θ k) (xs h) ∈ Icc (0 : ℝ) 1) : mixtureLogLik w f θ xs ≤ 0 :=
  Finset.sum_nonpos fun h _ =>
    Real.log_nonpos (mixtureLik_mem_Icc hw hsum (hf h)).1 (mixtureLik_mem_Icc hw hsum (hf h)).2

/-- **Likelihood-ratio statistic.** For the maximized log-likelihood $\ell_0$ of a null model
and $\ell_1$ of an alternative model, the likelihood-ratio statistic is
$2\Delta\ell = 2(\ell_1 - \ell_0)$.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect
Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, Protocol, "Site Models
With Heterogeneous ω Across Sites" ($2\Delta\ell = 2(\ell_1 - \ell_0)$). -/
def lrtStatistic (ℓ₀ ℓ₁ : ℝ) : ℝ :=
  2 * (ℓ₁ - ℓ₀)

/-- **Chi-square likelihood-ratio test.** With $df$ degrees of freedom and level $\alpha$, the
test rejects the null model with maximized log-likelihood $\ell_0$ in favour of the alternative
with maximized log-likelihood $\ell_1$ when $2(\ell_1 - \ell_0) > c_{df,\alpha}$, the upper
critical value of $\chi^2_{df}$ (`ProbabilityTheory.chiSquareCriticalValue df α`, which is $0$
for $\alpha \notin (0, 1)$).

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect
Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection of
Adaptive Molecular Evolution Under Models of Codon Substitution", third paragraph (chi-square test
of $2\Delta\ell$ with the difference in the number of free parameters as degrees of freedom). -/
def ChiSquareLRTRejects (df : ℕ) (α ℓ₀ ℓ₁ : ℝ) : Prop :=
  chiSquareCriticalValue df α < lrtStatistic ℓ₀ ℓ₁

/-- **Nested models have ordered maximized log-likelihoods.** Let $\ell_0$ be a log-likelihood
on a nonempty null parameter set $S_0$ and $\ell_1$ a log-likelihood on an alternative parameter
set $S_1$, with an upper bound on $S_1$. If every null parameter $\theta \in S_0$ has an alternative
parameter $\theta' \in S_1$ with $\ell_1(\theta') = \ell_0(\theta)$, then
$\sup_{S_0} \ell_0 \le \sup_{S_1} \ell_1$.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect
Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, Protocol, "Site Models
With Heterogeneous ω Across Sites" (nested site models compared with the LRT). -/
theorem sSup_image_le_sSup_image_of_nested {Θ₀ Θ₁ : Type*} {ℓ₀ : Θ₀ → ℝ} {ℓ₁ : Θ₁ → ℝ}
    {S₀ : Set Θ₀} {S₁ : Set Θ₁} (hne : S₀.Nonempty) (hbdd : BddAbove (ℓ₁ '' S₁))
    (hnest : ∀ θ ∈ S₀, ∃ θ' ∈ S₁, ℓ₁ θ' = ℓ₀ θ) : sSup (ℓ₀ '' S₀) ≤ sSup (ℓ₁ '' S₁) := by
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨θ, hθ, rfl⟩
  obtain ⟨θ', hθ', h⟩ := hnest θ hθ
  rw [← h]
  exact le_csSup hbdd ⟨θ', hθ', rfl⟩

/-- **The likelihood-ratio statistic of nested models is nonnegative.** Let $\ell_0$ be a
log-likelihood on a nonempty null parameter set $S_0$ and $\ell_1$ a log-likelihood on an
alternative parameter set $S_1$, with an upper bound on $S_1$. If every null parameter has an
alternative parameter with the same log-likelihood, then
$2\bigl(\sup_{S_1} \ell_1 - \sup_{S_0} \ell_0\bigr) \ge 0$.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect
Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, Protocol, "Site Models
With Heterogeneous ω Across Sites", Table 3 ($2\Delta\ell \ge 0$ for the nested pairs). -/
theorem lrtStatistic_nonneg_of_nested {Θ₀ Θ₁ : Type*} {ℓ₀ : Θ₀ → ℝ} {ℓ₁ : Θ₁ → ℝ}
    {S₀ : Set Θ₀} {S₁ : Set Θ₁} (hne : S₀.Nonempty) (hbdd : BddAbove (ℓ₁ '' S₁))
    (hnest : ∀ θ ∈ S₀, ∃ θ' ∈ S₁, ℓ₁ θ' = ℓ₀ θ) :
    0 ≤ lrtStatistic (sSup (ℓ₀ '' S₀)) (sSup (ℓ₁ '' S₁)) := by
  have := sSup_image_le_sSup_image_of_nested hne hbdd hnest
  rw [lrtStatistic]
  linarith

/-- **The chi-square test with two degrees of freedom.** For every level $0 < \alpha < 1$, the
chi-square likelihood-ratio test with $2$ degrees of freedom rejects exactly when
$e^{\ell_0 - \ell_1} < \alpha$, that is when $2(\ell_1 - \ell_0) > -2 \log \alpha$.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect
Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection of
Adaptive Molecular Evolution Under Models of Codon Substitution", third paragraph (2 degrees of
freedom, critical values 5.99 and 9.21). -/
theorem chiSquareLRTRejects_two_iff {α ℓ₀ ℓ₁ : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    ChiSquareLRTRejects 2 α ℓ₀ ℓ₁ ↔ exp (ℓ₀ - ℓ₁) < α := by
  rw [ChiSquareLRTRejects, lrtStatistic, chiSquareCriticalValue_two hα,
    ← lt_log_iff_exp_lt hα.1]
  constructor <;> intro h <;> linarith

/-- **Median of an equal-probability class.** For a measure $\mu$ on $\mathbb{R}$ cut into $K$
classes of equal probability, the $k$-th class ($0 \le k < K$) is represented by its median, the
quantile of $\mu$ of level $(2k + 1)/(2K)$:
`ProbabilityTheory.cdfQuantile μ ((2 * k + 1) / (2 * K))`.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect
Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection of
Adaptive Molecular Evolution Under Models of Codon Substitution", Table 1 (M7: the beta distribution
with 10 site classes). -/
def classMedian (μ : Measure ℝ) (K : ℕ) (k : Fin K) : ℝ :=
  cdfQuantile μ ((2 * ((k : ℕ) : ℝ) + 1) / (2 * (K : ℝ)))

/-- **Class levels lie in the open unit interval.** For $K$ classes and $0 \le k < K$, the level
$(2k + 1)/(2K)$ of the $k$-th class median lies in $(0, 1)$.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect
Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection of
Adaptive Molecular Evolution Under Models of Codon Substitution", Table 1 (M7: the beta distribution
with 10 site classes). -/
theorem classLevel_mem_Ioo (k : Fin K) :
    (2 * ((k : ℕ) : ℝ) + 1) / (2 * (K : ℝ)) ∈ Ioo (0 : ℝ) 1 := by
  have hk : ((k : ℕ) : ℝ) + 1 ≤ K := by exact_mod_cast k.isLt
  have hK : (0 : ℝ) < K := by exact_mod_cast k.pos
  refine ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩

/-- **Quantiles of a law carried by an interval.** Let $\mu$ be a probability measure on
$\mathbb{R}$ with $\mu$-almost every point in $[a, b]$. Then every quantile
$Q_\mu(u)$ with $0 < u < 1$ lies in $[a, b]$.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect
Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection of
Adaptive Molecular Evolution Under Models of Codon Substitution", Table 1 (M7: $0 \le \omega \le 1$
under the beta distribution). -/
theorem cdfQuantile_mem_Icc_of_ae_mem_Icc {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b u : ℝ}
    (h : ∀ᵐ x ∂μ, x ∈ Icc a b) (hu : u ∈ Ioo (0 : ℝ) 1) : cdfQuantile μ u ∈ Icc a b := by
  have hnull : μ {x | x ∉ Icc a b} = 0 := ae_iff.1 h
  constructor
  · by_contra hlt
    have hlt' : cdfQuantile μ u < a := lt_of_not_ge hlt
    have hmem := cdfQuantile_mem μ hu
    have h0 : μ (Iic (cdfQuantile μ u)) = 0 :=
      measure_mono_null (show Iic (cdfQuantile μ u) ⊆ {x | x ∉ Icc a b} from
        fun x hx hx' => absurd (lt_of_le_of_lt hx hlt') (not_lt.2 hx'.1)) hnull
    rw [cdf_eq_real, measureReal_def, h0, ENNReal.toReal_zero] at hmem
    linarith [hu.1]
  · have h1 : μ (Iic b) = 1 :=
      (prob_compl_eq_zero_iff measurableSet_Iic).1
        (measure_mono_null (show (Iic b)ᶜ ⊆ {x | x ∉ Icc a b} from fun x hx hx' => hx hx'.2)
          hnull)
    rw [cdfQuantile_le_iff μ hu, cdf_eq_real, measureReal_def, h1, ENNReal.toReal_one]
    exact hu.2.le

/-- **Class medians of a law carried by an interval.** Let $\mu$ be a probability measure on
$\mathbb{R}$ with $\mu$-almost every point in $[a, b]$. For $K$ classes and $0 \le k < K$, the
$k$-th class median of $\mu$ lies in $[a, b]$.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect
Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection of
Adaptive Molecular Evolution Under Models of Codon Substitution", Table 1 (M7: $0 \le \omega \le 1$
under the beta distribution). -/
theorem classMedian_mem_Icc_of_ae_mem_Icc {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b : ℝ}
    (h : ∀ᵐ x ∂μ, x ∈ Icc a b) (k : Fin K) : classMedian μ K k ∈ Icc a b :=
  cdfQuantile_mem_Icc_of_ae_mem_Icc h (classLevel_mem_Ioo k)

/-- **Beta class medians lie in the unit interval.** For shape parameters $p, q > 0$, $K$
classes and $0 \le k < K$, the $k$-th class median of the beta law $\mathrm{Beta}(p, q)$ lies in
$[0, 1]$.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect
Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection of
Adaptive Molecular Evolution Under Models of Codon Substitution", Table 1 (M7: $0 \le \omega \le 1$
under the beta distribution). -/
theorem classMedian_betaMeasure_mem_Icc {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (k : Fin K) :
    classMedian (betaMeasure p q) K k ∈ Icc (0 : ℝ) 1 := by
  have := isProbabilityMeasureBeta hp hq
  exact classMedian_mem_Icc_of_ae_mem_Icc (ae_mem_Icc_betaMeasure p q) k

/-- **A class median has cumulative probability (2k + 1)/(2K).** Let $\mu$ be a measure on
$\mathbb{R}$ whose cumulative distribution function $F_\mu$ is continuous. For $K$ classes and
$0 \le k < K$, the $k$-th class median $m_k$ satisfies $F_\mu(m_k) = (2k + 1)/(2K)$.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect
Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection of
Adaptive Molecular Evolution Under Models of Codon Substitution", Table 1 (M7: the beta distribution
with 10 site classes). -/
theorem cdf_classMedian {μ : Measure ℝ} (hcont : Continuous (cdf μ)) (k : Fin K) :
    cdf μ (classMedian μ K k) = (2 * ((k : ℕ) : ℝ) + 1) / (2 * (K : ℝ)) :=
  cdf_cdfQuantile_eq_of_continuous μ hcont (classLevel_mem_Ioo k)

/-- **The beta cumulative distribution function is continuous.** For shape parameters
$p, q > 0$, the cumulative distribution function of $\mathrm{Beta}(p, q)$ is continuous on
$\mathbb{R}$.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect
Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection of
Adaptive Molecular Evolution Under Models of Codon Substitution", Table 1 (M7: the beta distribution
with 10 site classes). -/
theorem continuous_cdf_betaMeasure {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Continuous (cdf (betaMeasure p q)) := by
  have := isProbabilityMeasureBeta hp hq
  refine continuous_iff_continuousAt.2 fun x => ?_
  refine (MathlibExt.Probability.CdfContinuityPoints.continuousAt_cdf_iff_measure_singleton_eq_zero
    _ x).2 ?_
  rw [betaMeasure, withDensity_apply _ (measurableSet_singleton x)]
  exact setLIntegral_measure_zero _ _ Real.volume_singleton

/-- **Beta class medians split the law into equal halves of each class.** For shape parameters
$p, q > 0$, $K$ classes and $0 \le k < K$, the $k$-th class median $m_k$ of $\mathrm{Beta}(p, q)$
satisfies $\mathrm{Beta}(p, q)((-\infty, m_k]) = (2k + 1)/(2K)$.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect
Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection of
Adaptive Molecular Evolution Under Models of Codon Substitution", Table 1 (M7: the beta distribution
with 10 site classes). -/
theorem cdf_classMedian_betaMeasure {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (k : Fin K) :
    cdf (betaMeasure p q) (classMedian (betaMeasure p q) K k) =
      (2 * ((k : ℕ) : ℝ) + 1) / (2 * (K : ℝ)) :=
  cdf_classMedian (continuous_cdf_betaMeasure hp hq) k

end

end

end MathlibExt.Probability.Statistics.NestedMixtureLRT
