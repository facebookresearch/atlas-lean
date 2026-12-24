/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.WicksellKibble
public import MathlibExt.Probability.Statistics.EstimatedInformation

/-!
# Ratio-of-correlated-gammas regression and its Wald test

In the ratio-of-correlated-gammas (RCG) model of Weinhold, Wahl, Pechlivanis, Hoffmann and Schmid,
the beta value $b = M/(M + U)$ of a CpG site comes from methylated and unmethylated intensities
$(M, U)$ that, given covariates $x$, form a Wicksell–Kibble pair with common shape $\alpha$,
correlation $\rho$ and rates $\lambda_m = \exp(x^\top\zeta_m)$, $\lambda_u = \exp(x^\top\zeta_u)$.
The density of $b$ given $x$ is the ratio density `ratioPDFReal` at the rate ratio
$\theta = \exp(x^\top\gamma)$, where $\gamma = \zeta_m - \zeta_u$. Covariates are vectors
$x : \iota \to \mathbb R$; the source's covariate vectors $(1, X_1, \dots, X_p)$ carry a constant
coordinate for the intercept, which nothing here requires.

This module defines the model's conditional density and log-likelihood, the conditional means of
the two intensities, unassociated covariates, the observed information in $\gamma$, the Wald
statistic of $H_0 : \gamma_k = 0$ and maximum-likelihood estimates. The asymptotic standard
normality of the Wald statistic under $H_0$ is not stated here.

## Main definitions

* `rcgDensity`, `rcgLogLikelihood`: the conditional density of a beta value and the
  log-likelihood of a sample.
* `rateLogLikelihood`: the log-likelihood in terms of the two coefficient vectors of the rates.
* `meanMethylated`, `meanUnmethylated`: the conditional means $\mathrm E(M \mid x)$ and
  $\mathrm E(U \mid x)$.
* `IsUnassociated`: covariates whose changes multiply both conditional means by the same factor.
* `rcgObservedInformation`, `rcgWaldStatistic`: the observed information in $\gamma$ and the Wald
  statistic $Z_k$.
* `IsMaxLikelihoodEstimate`: maximizers of the log-likelihood.

## Main statements

* `rcgLogLikelihood_eq`: the explicit log-likelihood.
* `rateLogLikelihood_eq`, `rateLogLikelihood_eq_of_sub_eq`: the log-likelihood depends on the
  coefficient vectors of the rates only through their difference $\gamma$.
* `log_meanMethylated`, `log_meanUnmethylated`: the log-linear conditional means.
* `meanUnmethylated_div_meanMethylated`: the mean ratio is $\exp(x^\top\gamma)$.
* `isUnassociated_iff`: a covariate is unassociated exactly when $\gamma_k = 0$.
* `rcgObservedInformation_eq_smul`: the observed information is $n$ times the averaged observed
  information `EstimatedInformation.observedInformation`.

## References

* [L. Weinhold, S. Wahl, S. Pechlivanis, P. Hoffmann and M. Schmid, *A statistical model for the
  analysis of beta values in DNA methylation studies*][weinhold2016statistical]
-/

open ProbabilityTheory ProbabilityTheory.WicksellKibble MathlibExt.Probability.Statistics
open scoped RealInnerProductSpace

public section

namespace Domains.Biology.Omics.RatioOfCorrelatedGammasRegression

variable {ι : Type*} [Fintype ι]

/-- **The RCG conditional density.** For shape $\alpha > 0$, correlation $0 < \rho < 1$ and
coefficient vector $\gamma$, the density of a beta value $b$ given covariates $x$, at an
observation $z = (b, x)$: the Wicksell–Kibble ratio density `ratioPDFReal` at the rate ratio
$\theta = \exp(x^\top\gamma)$. The same formula defines it for all real $\alpha$ and $\rho$; it
is $0$ for $b \notin (0, 1)$.

Source: [L. Weinhold, S. Wahl, S. Pechlivanis, P. Hoffmann and M. Schmid, *A statistical model
for the analysis of beta values in DNA methylation studies* (Proposition 1, Eq. (9);
Proposition 2; the sentence introducing Eq. (13))][weinhold2016statistical], with $\alpha > 0$
and $0 < \rho < 1$ (Eq. (6)). -/
noncomputable def rcgDensity (α ρ : ℝ) (γ : EuclideanSpace ℝ ι) (z : ℝ × (ι → ℝ)) : ℝ :=
  ratioPDFReal α (Real.exp (∑ j, z.2 j * γ j)) ρ z.1

/-- **The RCG log-likelihood.** The log-likelihood
$\ell(\alpha, \rho, \gamma) = \sum_{i < n} \log f(b_i \mid x_i)$ of the observations
$z_i = (b_i, x_i)$, $i < n$, with $f$ the conditional density `rcgDensity`. With Lean's
`Real.log 0 = 0`, an observation with $b_i \notin (0, 1)$ contributes $0$, and the empty sample
has log-likelihood $0$.

Source: [L. Weinhold, S. Wahl, S. Pechlivanis, P. Hoffmann and M. Schmid, *A statistical model
for the analysis of beta values in DNA methylation studies* (Proposition 2, Eq. (10); the
sentence introducing Eq. (13))][weinhold2016statistical]. -/
noncomputable def rcgLogLikelihood (α ρ : ℝ) (γ : EuclideanSpace ℝ ι) (n : ℕ)
    (z : ℕ → ℝ × (ι → ℝ)) : ℝ :=
  ∑ i ∈ Finset.range n, Real.log (rcgDensity α ρ γ (z i))

private theorem log_rcgDensity {α ρ : ℝ} (hα : 0 < α) (hρ : ρ < 1) (γ : EuclideanSpace ℝ ι)
    {z : ℝ × (ι → ℝ)} (hb : z.1 ∈ Set.Ioo 0 1) :
    Real.log (rcgDensity α ρ γ z) =
      Real.log (Real.Gamma (2 * α)) - 2 * Real.log (Real.Gamma α) + α * ∑ j, z.2 j * γ j +
        α * Real.log (1 - ρ) + Real.log ((Real.exp (∑ j, z.2 j * γ j) - 1) * z.1 + 1) +
        (α - 1) * Real.log (z.1 * (1 - z.1)) -
        (α + 1 / 2) * Real.log (((Real.exp (∑ j, z.2 j * γ j) - 1) * z.1 + 1) ^ 2 -
          4 * ρ * Real.exp (∑ j, z.2 j * γ j) * (z.1 * (1 - z.1))) := by
  obtain ⟨b, x⟩ := z
  simp only at hb ⊢
  rw [rcgDensity, ratioPDFReal, ite_eq_left (show 0 < b ∧ b < 1 from hb)]
  dsimp only
  generalize ∑ j, x j * γ j = η
  have hθ : 0 < Real.exp η := Real.exp_pos η
  have hw : 0 < b * (1 - b) := mul_pos hb.1 (sub_pos.mpr hb.2)
  have hl : 0 < Real.exp η * b + (1 - b) := add_pos (mul_pos hθ hb.1) (sub_pos.mpr hb.2)
  have hd := ratioDiscriminant_pos hθ hρ (Set.Ioo_subset_Icc_self hb)
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ
  have hΓ := Real.Gamma_pos_of_pos hα
  have hA : 0 < 1 / beta α α := one_div_pos.mpr (beta_pos hα hα)
  have hB : 0 < (Real.exp η * (1 - ρ)) ^ α := Real.rpow_pos_of_pos (mul_pos hθ h1ρ) α
  have hC : 0 < (b * (1 - b)) ^ (α - 1) := Real.rpow_pos_of_pos hw _
  have hD := Real.rpow_pos_of_pos hd (α + 1 / 2)
  have hl' : (Real.exp η - 1) * b + 1 = Real.exp η * b + (1 - b) := by ring
  rw [hl', Real.log_div (mul_pos (mul_pos (mul_pos hA hB) hC) hl).ne' hD.ne',
    Real.log_mul (mul_pos (mul_pos hA hB) hC).ne' hl.ne', Real.log_mul (mul_pos hA hB).ne' hC.ne',
    Real.log_mul hA.ne' hB.ne', Real.log_rpow (mul_pos hθ h1ρ), Real.log_rpow hw,
    Real.log_rpow hd, Real.log_mul hθ.ne' h1ρ.ne', Real.log_exp, one_div, Real.log_inv, beta,
    Real.log_div (mul_pos hΓ hΓ).ne' (Real.Gamma_pos_of_pos (add_pos hα hα)).ne',
    Real.log_mul hΓ.ne' hΓ.ne', ← two_mul]
  ring_nf

/-- **The RCG log-likelihood, explicitly.** For shape $\alpha > 0$, correlation $\rho < 1$ and
beta values $b_i \in (0, 1)$, write $\eta_i = x_i^\top\gamma$. Then
$$\ell(\alpha, \rho, \gamma) = \sum_{i < n} \Big[\log\Gamma(2\alpha) - 2\log\Gamma(\alpha)
  + \alpha\eta_i + \alpha\log(1 - \rho) + \log\big((e^{\eta_i} - 1)b_i + 1\big)
  + (\alpha - 1)\log\big(b_i(1 - b_i)\big) - \big(\alpha + \tfrac12\big)
  \log\Big(\big((e^{\eta_i} - 1)b_i + 1\big)^2 - 4\rho e^{\eta_i} b_i(1 - b_i)\Big)\Big].$$

Source: [L. Weinhold, S. Wahl, S. Pechlivanis, P. Hoffmann and M. Schmid, *A statistical model
for the analysis of beta values in DNA methylation studies* (Proposition 2, Eq. (10); the
sentence introducing Eq. (13))][weinhold2016statistical], at $\theta_i = \exp(x_i^\top\gamma)$,
for $\alpha > 0$ and $0 < \rho < 1$ (Eq. (6)). That the formula holds for every $\rho < 1$ is
derived here. -/
theorem rcgLogLikelihood_eq {α ρ : ℝ} (hα : 0 < α) (hρ : ρ < 1) (γ : EuclideanSpace ℝ ι)
    {n : ℕ} {z : ℕ → ℝ × (ι → ℝ)} (hb : ∀ i < n, (z i).1 ∈ Set.Ioo 0 1) :
    rcgLogLikelihood α ρ γ n z = ∑ i ∈ Finset.range n,
      (Real.log (Real.Gamma (2 * α)) - 2 * Real.log (Real.Gamma α) + α * ∑ j, (z i).2 j * γ j +
        α * Real.log (1 - ρ) + Real.log ((Real.exp (∑ j, (z i).2 j * γ j) - 1) * (z i).1 + 1) +
        (α - 1) * Real.log ((z i).1 * (1 - (z i).1)) -
        (α + 1 / 2) * Real.log (((Real.exp (∑ j, (z i).2 j * γ j) - 1) * (z i).1 + 1) ^ 2 -
          4 * ρ * Real.exp (∑ j, (z i).2 j * γ j) * ((z i).1 * (1 - (z i).1)))) :=
  Finset.sum_congr rfl fun i hi => log_rcgDensity hα hρ γ (hb i (Finset.mem_range.mp hi))

/-- **The log-likelihood in the rates.** For coefficient vectors $\zeta_m$ and $\zeta_u$ of the
rates $\lambda_{m,i} = \exp(x_i^\top\zeta_m)$ and $\lambda_{u,i} = \exp(x_i^\top\zeta_u)$, the sum
$\sum_{i < n} \log f_b(b_i)$ over the observations $z_i = (b_i, x_i)$ of the Wicksell–Kibble
ratio density `ratioPDFReal` at the rate ratio $\theta_i = \lambda_{m,i}/\lambda_{u,i}$.

Source: [L. Weinhold, S. Wahl, S. Pechlivanis, P. Hoffmann and M. Schmid, *A statistical model
for the analysis of beta values in DNA methylation studies* (Proposition 2, Eq. (10);
Eqs. (11)–(12) and the clause after them)][weinhold2016statistical]. -/
noncomputable def rateLogLikelihood (α ρ : ℝ) (ζm ζu : EuclideanSpace ℝ ι) (n : ℕ)
    (z : ℕ → ℝ × (ι → ℝ)) : ℝ :=
  ∑ i ∈ Finset.range n, Real.log (ratioPDFReal α
    (Real.exp (∑ j, (z i).2 j * ζm j) / Real.exp (∑ j, (z i).2 j * ζu j)) ρ (z i).1)

/-- **The log-likelihood depends on the rates through their contrast.** The log-likelihood in the
rates with coefficient vectors $\zeta_m$ and $\zeta_u$ equals the RCG log-likelihood at
$\gamma = \zeta_m - \zeta_u$.

Source: [L. Weinhold, S. Wahl, S. Pechlivanis, P. Hoffmann and M. Schmid, *A statistical model
for the analysis of beta values in DNA methylation studies* (the sentences after Proposition 2
and introducing Eq. (13))][weinhold2016statistical]. -/
theorem rateLogLikelihood_eq (α ρ : ℝ) (ζm ζu : EuclideanSpace ℝ ι) (n : ℕ)
    (z : ℕ → ℝ × (ι → ℝ)) :
    rateLogLikelihood α ρ ζm ζu n z = rcgLogLikelihood α ρ (ζm - ζu) n z := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rcgDensity, ← Real.exp_sub, ← Finset.sum_sub_distrib]
  simp only [PiLp.sub_apply, mul_sub]

/-- **The rates enter the likelihood only through their contrast.** Two pairs of coefficient
vectors $(\zeta_m, \zeta_u)$ and $(\zeta_m', \zeta_u')$ with
$\zeta_m - \zeta_u = \zeta_m' - \zeta_u'$ give the same log-likelihood in the rates, for every
sample.

Source: [L. Weinhold, S. Wahl, S. Pechlivanis, P. Hoffmann and M. Schmid, *A statistical model
for the analysis of beta values in DNA methylation studies* (the sentences after Proposition 2
and introducing Eq. (13))][weinhold2016statistical]; that $\zeta_m$ and $\zeta_u$ are not
identified separately is from the ATLAS roadmap page *Ratio-of-correlated-gammas regression and
its Wald test*. -/
theorem rateLogLikelihood_eq_of_sub_eq (α ρ : ℝ) {ζm ζu ζm' ζu' : EuclideanSpace ℝ ι}
    (h : ζm - ζu = ζm' - ζu') (n : ℕ) (z : ℕ → ℝ × (ι → ℝ)) :
    rateLogLikelihood α ρ ζm ζu n z = rateLogLikelihood α ρ ζm' ζu' n z := by
  rw [rateLogLikelihood_eq, rateLogLikelihood_eq, h]

/-- **Conditional mean of the methylated intensity.** Given covariates $x$, the methylated
intensity $M$ of the RCG model with shape $\alpha > 0$ is gamma distributed with shape $\alpha$ and
rate $\lambda_m = \exp(x^\top\zeta_m)$; this is its mean $\mathrm E(M \mid x) = \alpha/\lambda_m$.

Source: [L. Weinhold, S. Wahl, S. Pechlivanis, P. Hoffmann and M. Schmid, *A statistical model
for the analysis of beta values in DNA methylation studies* (Eqs. (7) and (11), and the text
between them)][weinhold2016statistical]. -/
noncomputable def meanMethylated (α : ℝ) (ζm : EuclideanSpace ℝ ι) (x : ι → ℝ) : ℝ :=
  α / Real.exp (∑ j, x j * ζm j)

/-- **Conditional mean of the unmethylated intensity.** Given covariates $x$, the unmethylated
intensity $U$ of the RCG model with shape $\alpha > 0$ is gamma distributed with shape $\alpha$
and rate $\lambda_u = \exp(x^\top\zeta_u)$; this is its mean
$\mathrm E(U \mid x) = \alpha/\lambda_u$.

Source: [L. Weinhold, S. Wahl, S. Pechlivanis, P. Hoffmann and M. Schmid, *A statistical model
for the analysis of beta values in DNA methylation studies* (Eqs. (8) and (12), and the text
between them)][weinhold2016statistical]. -/
noncomputable def meanUnmethylated (α : ℝ) (ζu : EuclideanSpace ℝ ι) (x : ι → ℝ) : ℝ :=
  α / Real.exp (∑ j, x j * ζu j)

/-- **The log-linear mean of the methylated intensity.** For a shape $\alpha > 0$,
$\log \mathrm E(M \mid x) = \log\alpha - x^\top\zeta_m$.

Source: [L. Weinhold, S. Wahl, S. Pechlivanis, P. Hoffmann and M. Schmid, *A statistical model
for the analysis of beta values in DNA methylation studies* (Eq. (11))][weinhold2016statistical]. -/
theorem log_meanMethylated {α : ℝ} (hα : 0 < α) (ζm : EuclideanSpace ℝ ι) (x : ι → ℝ) :
    Real.log (meanMethylated α ζm x) = Real.log α - ∑ j, x j * ζm j := by
  rw [meanMethylated, Real.log_div hα.ne' (Real.exp_pos _).ne', Real.log_exp]

/-- **The log-linear mean of the unmethylated intensity.** For a shape $\alpha > 0$,
$\log \mathrm E(U \mid x) = \log\alpha - x^\top\zeta_u$.

Source: [L. Weinhold, S. Wahl, S. Pechlivanis, P. Hoffmann and M. Schmid, *A statistical model
for the analysis of beta values in DNA methylation studies* (Eq. (12))][weinhold2016statistical]. -/
theorem log_meanUnmethylated {α : ℝ} (hα : 0 < α) (ζu : EuclideanSpace ℝ ι) (x : ι → ℝ) :
    Real.log (meanUnmethylated α ζu x) = Real.log α - ∑ j, x j * ζu j := by
  rw [meanUnmethylated, Real.log_div hα.ne' (Real.exp_pos _).ne', Real.log_exp]

/-- **The mean ratio.** For a shape $\alpha \ne 0$, the ratio of the conditional means is
$\mathrm E(U \mid x)/\mathrm E(M \mid x) = \exp(x^\top\gamma)$ with $\gamma = \zeta_m - \zeta_u$.

Source: [L. Weinhold, S. Wahl, S. Pechlivanis, P. Hoffmann and M. Schmid, *A statistical model
for the analysis of beta values in DNA methylation studies* (the sentence introducing
Eq. (13))][weinhold2016statistical]. -/
theorem meanUnmethylated_div_meanMethylated {α : ℝ} (hα : α ≠ 0) (ζm ζu : EuclideanSpace ℝ ι)
    (x : ι → ℝ) :
    meanUnmethylated α ζu x / meanMethylated α ζm x = Real.exp (∑ j, x j * (ζm - ζu) j) := by
  simp only [meanUnmethylated, meanMethylated, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib,
    Real.exp_sub]
  field_simp

/-- **Unassociated covariates.** Covariate $k$ is unassociated with the beta value when changing
$x_k$ by any $t$, with the other covariates fixed, multiplies $\mathrm E(M \mid x)$ and
$\mathrm E(U \mid x)$ by the same factor, for all covariates $x$.

Source: [L. Weinhold, S. Wahl, S. Pechlivanis, P. Hoffmann and M. Schmid, *A statistical model
for the analysis of beta values in DNA methylation studies* (the paragraph after
Eq. (13))][weinhold2016statistical], where a covariate with the same effect on both intensities
is not associated with the methylation status; the formulation by a common factor of the two
conditional means is from the ATLAS roadmap page *Ratio-of-correlated-gammas regression and its
Wald test*. -/
def IsUnassociated [DecidableEq ι] (α : ℝ) (ζm ζu : EuclideanSpace ℝ ι) (k : ι) : Prop :=
  ∀ (x : ι → ℝ) (t : ℝ), meanMethylated α ζm (x + t • Pi.single k 1) / meanMethylated α ζm x =
    meanUnmethylated α ζu (x + t • Pi.single k 1) / meanUnmethylated α ζu x

private theorem shift_mean [DecidableEq ι] {α : ℝ} (hα : α ≠ 0) (ζ : EuclideanSpace ℝ ι)
    (x : ι → ℝ) (t : ℝ) (k : ι) :
    α / Real.exp (∑ j, (x + t • Pi.single k (1 : ℝ) : ι → ℝ) j * ζ j) /
        (α / Real.exp (∑ j, x j * ζ j)) = Real.exp (-(t * ζ k)) := by
  have hs : ∑ j, (x + t • Pi.single k (1 : ℝ) : ι → ℝ) j * ζ j = ∑ j, x j * ζ j + t * ζ k := by
    simp [add_mul, Finset.sum_add_distrib, Pi.single_apply]
  rw [hs, Real.exp_add, Real.exp_neg]
  field_simp

/-- **Unassociated exactly when the contrast vanishes.** For a shape $\alpha \ne 0$, covariate $k$
is unassociated with the beta value if and only if $\gamma_k = 0$, where
$\gamma = \zeta_m - \zeta_u$.

Source: [L. Weinhold, S. Wahl, S. Pechlivanis, P. Hoffmann and M. Schmid, *A statistical model
for the analysis of beta values in DNA methylation studies* (the paragraph after
Eq. (13))][weinhold2016statistical], for the implication from $\gamma_k = 0$; the equivalence is
from the ATLAS roadmap page *Ratio-of-correlated-gammas regression and its Wald test*. -/
theorem isUnassociated_iff [DecidableEq ι] {α : ℝ} (hα : α ≠ 0) (ζm ζu : EuclideanSpace ℝ ι)
    (k : ι) : IsUnassociated α ζm ζu k ↔ (ζm - ζu) k = 0 := by
  simp only [IsUnassociated, meanMethylated, meanUnmethylated, shift_mean hα, PiLp.sub_apply,
    sub_eq_zero]
  refine ⟨fun h => ?_, fun h x t => by rw [h]⟩
  have h1 := h 0 1
  simpa using h1

/-- **The observed information in $\gamma$.** For the observations $z_0, \dots, z_{n-1}$ and fixed
$\alpha$ and $\rho$, minus the sum over the sample of the derivatives at $\gamma$ of the score
vectors, the gradients in $\gamma$ of $\log f(b_i \mid x_i)$ (`VectorInference.score`): the
observed information $J = -\sum_{i < n} \partial^2 \log f(b_i \mid x_i)/\partial\gamma^2$, with
the second derivative taken as the derivative of the gradient. For $n = 0$ it is $0$.

Source: [L. Weinhold, S. Wahl, S. Pechlivanis, P. Hoffmann and M. Schmid, *A statistical model
for the analysis of beta values in DNA methylation studies* (section "Estimation and hypothesis
tests", the observed information before Eq. (14))][weinhold2016statistical]. -/
noncomputable def rcgObservedInformation (α ρ : ℝ) (n : ℕ) (z : ℕ → ℝ × (ι → ℝ))
    (γ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  -∑ i ∈ Finset.range n, fderiv ℝ (fun t => VectorInference.score (rcgDensity α ρ) t (z i)) γ

/-- **The observed information is a multiple of the averaged one.** The observed information in
$\gamma$ of a sample of size $n$ is $n$ times the averaged observed information
`EstimatedInformation.observedInformation` of the family `rcgDensity α ρ`.

Source: derived here. -/
theorem rcgObservedInformation_eq_smul (α ρ : ℝ) (n : ℕ) (z : ℕ → ℝ × (ι → ℝ))
    (γ : EuclideanSpace ℝ ι) :
    rcgObservedInformation α ρ n z γ =
      (n : ℝ) • EstimatedInformation.observedInformation (rcgDensity α ρ) n z γ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [rcgObservedInformation, EstimatedInformation.observedInformation]
  · rw [rcgObservedInformation, EstimatedInformation.observedInformation, smul_neg, smul_smul,
      mul_inv_cancel₀ (by positivity), one_smul]

/-- **The Wald statistic.** For a coefficient $k$, the statistic
$Z_k = \gamma_k / \sqrt{(J^{-1})_{kk}}$, where $J$ is the observed information
`rcgObservedInformation` at $(\alpha, \rho, \gamma)$ and
$(J^{-1})_{kk} = \langle e_k, J^{-1} e_k\rangle$. At maximum-likelihood estimates
(`IsMaxLikelihoodEstimate`) it is the statistic of the Wald test of $H_0 : \gamma_k = 0$. If $J$
is not invertible, `Ring.inverse` gives $0$, and if $(J^{-1})_{kk} \le 0$, `Real.sqrt` gives $0$;
in both cases $Z_k = 0$.

Source: [L. Weinhold, S. Wahl, S. Pechlivanis, P. Hoffmann and M. Schmid, *A statistical model
for the analysis of beta values in DNA methylation studies* (section "Estimation and hypothesis
tests", Eq. (14))][weinhold2016statistical], for the coefficients of the covariates other than
the intercept. -/
noncomputable def rcgWaldStatistic [DecidableEq ι] (α ρ : ℝ) (n : ℕ) (z : ℕ → ℝ × (ι → ℝ))
    (γ : EuclideanSpace ℝ ι) (k : ι) : ℝ :=
  γ k / Real.sqrt ⟪EuclideanSpace.single k (1 : ℝ),
    Ring.inverse (rcgObservedInformation α ρ n z γ) (EuclideanSpace.single k 1)⟫

/-- **Maximum-likelihood estimates.** $(\hat\alpha, \hat\rho, \hat\gamma)$ maximizes the RCG
log-likelihood of the sample over shapes $\alpha > 0$, correlations $0 < \rho < 1$ and
coefficient vectors $\gamma$. The predicate does not assert that a maximizer exists.

Source: [L. Weinhold, S. Wahl, S. Pechlivanis, P. Hoffmann and M. Schmid, *A statistical model
for the analysis of beta values in DNA methylation studies* (Eq. (6); section "Estimation and
hypothesis tests", first paragraph)][weinhold2016statistical]. -/
def IsMaxLikelihoodEstimate (n : ℕ) (z : ℕ → ℝ × (ι → ℝ)) (α ρ : ℝ)
    (γ : EuclideanSpace ℝ ι) : Prop :=
  0 < α ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ (α' ρ' : ℝ) (γ' : EuclideanSpace ℝ ι), 0 < α' → 0 < ρ' → ρ' < 1 →
    rcgLogLikelihood α' ρ' γ' n z ≤ rcgLogLikelihood α ρ γ n z

/-! ### Unfolding lemmas

The definitions above are not exposed; importers unfold them with these lemmas. -/

-- Unfolds `rcgDensity`.
theorem rcgDensity_def (α ρ : ℝ) (γ : EuclideanSpace ℝ ι) (z : ℝ × (ι → ℝ)) :
    rcgDensity α ρ γ z = ratioPDFReal α (Real.exp (∑ j, z.2 j * γ j)) ρ z.1 := by
  rw [rcgDensity]

-- Unfolds `rcgLogLikelihood`.
theorem rcgLogLikelihood_def (α ρ : ℝ) (γ : EuclideanSpace ℝ ι) (n : ℕ)
    (z : ℕ → ℝ × (ι → ℝ)) :
    rcgLogLikelihood α ρ γ n z = ∑ i ∈ Finset.range n, Real.log (rcgDensity α ρ γ (z i)) := by
  rw [rcgLogLikelihood]

-- Unfolds `rateLogLikelihood`.
theorem rateLogLikelihood_def (α ρ : ℝ) (ζm ζu : EuclideanSpace ℝ ι) (n : ℕ)
    (z : ℕ → ℝ × (ι → ℝ)) :
    rateLogLikelihood α ρ ζm ζu n z = ∑ i ∈ Finset.range n, Real.log (ratioPDFReal α
      (Real.exp (∑ j, (z i).2 j * ζm j) / Real.exp (∑ j, (z i).2 j * ζu j)) ρ (z i).1) := by
  rw [rateLogLikelihood]

-- Unfolds `meanMethylated`.
theorem meanMethylated_def (α : ℝ) (ζm : EuclideanSpace ℝ ι) (x : ι → ℝ) :
    meanMethylated α ζm x = α / Real.exp (∑ j, x j * ζm j) := by
  rw [meanMethylated]

-- Unfolds `meanUnmethylated`.
theorem meanUnmethylated_def (α : ℝ) (ζu : EuclideanSpace ℝ ι) (x : ι → ℝ) :
    meanUnmethylated α ζu x = α / Real.exp (∑ j, x j * ζu j) := by
  rw [meanUnmethylated]

-- Unfolds `IsUnassociated`.
theorem isUnassociated_def [DecidableEq ι] (α : ℝ) (ζm ζu : EuclideanSpace ℝ ι) (k : ι) :
    IsUnassociated α ζm ζu k ↔ ∀ (x : ι → ℝ) (t : ℝ),
      meanMethylated α ζm (x + t • Pi.single k 1) / meanMethylated α ζm x =
        meanUnmethylated α ζu (x + t • Pi.single k 1) / meanUnmethylated α ζu x := by
  rw [IsUnassociated]

-- Unfolds `rcgObservedInformation`.
theorem rcgObservedInformation_def (α ρ : ℝ) (n : ℕ) (z : ℕ → ℝ × (ι → ℝ))
    (γ : EuclideanSpace ℝ ι) :
    rcgObservedInformation α ρ n z γ =
      -∑ i ∈ Finset.range n,
        fderiv ℝ (fun t => VectorInference.score (rcgDensity α ρ) t (z i)) γ := by
  rw [rcgObservedInformation]

-- Unfolds `rcgWaldStatistic`.
theorem rcgWaldStatistic_def [DecidableEq ι] (α ρ : ℝ) (n : ℕ) (z : ℕ → ℝ × (ι → ℝ))
    (γ : EuclideanSpace ℝ ι) (k : ι) :
    rcgWaldStatistic α ρ n z γ k = γ k / Real.sqrt ⟪EuclideanSpace.single k (1 : ℝ),
      Ring.inverse (rcgObservedInformation α ρ n z γ) (EuclideanSpace.single k 1)⟫ := by
  rw [rcgWaldStatistic]

-- Unfolds `IsMaxLikelihoodEstimate`.
theorem isMaxLikelihoodEstimate_def (n : ℕ) (z : ℕ → ℝ × (ι → ℝ)) (α ρ : ℝ)
    (γ : EuclideanSpace ℝ ι) :
    IsMaxLikelihoodEstimate n z α ρ γ ↔ 0 < α ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ (α' ρ' : ℝ) (γ' : EuclideanSpace ℝ ι), 0 < α' → 0 < ρ' → ρ' < 1 →
        rcgLogLikelihood α' ρ' γ' n z ≤ rcgLogLikelihood α ρ γ n z := by
  rw [IsMaxLikelihoodEstimate]

end Domains.Biology.Omics.RatioOfCorrelatedGammasRegression

end
