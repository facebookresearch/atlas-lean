/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.BetaUniformMixture

/-!
# At 0 < p < 1, a Beta(a, 1) density over the uniform one is at most −1/(e p ln p)

How much does a p-value $p$ say against a null hypothesis? Under the null the p-value is uniform on
$(0, 1)$; under a Beta$(a, 1)$ alternative, $a > 0$, it has the density $a p^{a - 1}$. For
$0 < p < 1$ the likelihood ratio $a p^{a - 1}$ of the alternative to the null is at most
$B(p) = -1/(e p \ln p)$ for every real $a$, with equality exactly at $a = -1/\ln p$. In the
beta-uniform two-groups model with prior null probability $0 < \lambda < 1$, the local false
discovery rate at $p$, a version of the conditional probability of the null given the p-value, is at
least $\lambda/(\lambda + (1 - \lambda) B(p))$ for every shape $a > 0$. For every alternative
density nonincreasing on $(0, 1]$ and a uniform null on $(0, 1]$, it is at least
$\pi_0/(\pi_0 + (1 - \pi_0)/p)$, $\pi_0$ the prior null probability.

* `mul_rpow_le_calibration`: for $0 < p < 1$ and every real $a$, $a p^{a - 1} \le B(p)$, with
  equality exactly at $a = -1/\ln p$; this shape is positive, and at most $1$ exactly when
  $p \le 1/e$.
* `localFdr_bumModel_ge`: in the beta-uniform two-groups model with $0 < \lambda < 1$ and a shape
  $a > 0$, for $0 < p < 1$, the local false discovery rate at $p$ is at least
  $\lambda/(\lambda + (1 - \lambda) B(p))$, with equality exactly at $a = -1/\ln p$.
* `mul_le_one_of_antitoneOn`: for $f \ge 0$ nonincreasing and integrable on $(0, 1]$ with
  $\int_0^1 f \le 1$, $p f(p) \le 1$ for every $p \in (0, 1]$.
* `localFdr_ge_of_antitoneOn`: in a two-groups model with null density $1$ on $(0, 1]$ and an
  alternative density nonincreasing on $(0, 1]$, the local false discovery rate at $p \in (0, 1]$ is
  at least $\pi_0/(\pi_0 + (1 - \pi_0)/p)$.

**Reading.** At $\lambda = 1/2$ and $p = 1/20$ the local false discovery rate is above $7/25$ for
every Beta$(a, 1)$ alternative, while the bound for all nonincreasing alternatives gives only
$1/21$.

## References

* T. Sellke, M. J. Bayarri and J. O. Berger, *Calibration of p values for testing precise null
  hypotheses*, The American Statistician 55 (2001).
* B. Efron, R. Tibshirani, J. D. Storey and V. Tusher, *Empirical Bayes analysis of a microarray
  experiment*, Journal of the American Statistical Association 96 (2001).
* M. T. Dittrich, G. W. Klau, A. Rosenwald, T. Dandekar and T. Müller, *Identifying functional
  modules in protein–protein interaction networks: an integrated exact approach*, Bioinformatics 24
  (2008).
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.PValueCalibration

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.TwoGroupsTesting
open MathlibExt.Probability.Statistics.BetaUniformMixture

-- `x e^{1 - x} ≤ 1` for every real `x`, from Mathlib's `x e^{-x} ≤ e^{-1}`, with equality exactly
-- at `x = 1`.
private theorem mul_exp_one_sub_le (x : ℝ) :
    x * Real.exp (1 - x) ≤ 1 ∧ (x * Real.exp (1 - x) = 1 ↔ x = 1) := by
  have hpos := Real.exp_pos (1 - x)
  have hprod : Real.exp (x - 1) * Real.exp (1 - x) = 1 := by
    rw [← Real.exp_add]
    simp
  have hle1 : x * Real.exp (1 - x) ≤ 1 := by
    have h := Real.mul_exp_neg_le_exp_neg_one x
    have he : Real.exp (1 - x) = Real.exp 1 * Real.exp (-x) := by
      rw [← Real.exp_add]
      ring_nf
    have h1 : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
    rw [he, mul_left_comm]
    nlinarith [Real.exp_pos 1]
  refine ⟨hle1, ⟨fun h => ?_, fun h => by rw [h]; simp⟩⟩
  by_contra hx
  have hlt : x < Real.exp (x - 1) := by
    linarith [Real.add_one_lt_exp (show x - 1 ≠ 0 from sub_ne_zero.2 hx)]
  nlinarith

-- The likelihood ratio `a p^{a - 1}` times `e p L`, with `L = -log p`, is `aL e^{1 - aL}`.
private theorem mul_rpow_mul_eq {p a : ℝ} (hp0 : 0 < p) :
    a * p ^ (a - 1) * (Real.exp 1 * p * (-Real.log p)) =
      a * (-Real.log p) * Real.exp (1 - a * (-Real.log p)) := by
  have hp : p = Real.exp (Real.log p) := (Real.exp_log hp0).symm
  rw [Real.rpow_def_of_pos hp0]
  conv_lhs => rw [hp]
  have : Real.exp (Real.log p * (a - 1)) * (Real.exp 1 * Real.exp (Real.log p)) =
      Real.exp (1 - a * -Real.log p) := by
    rw [← Real.exp_add, ← Real.exp_add]
    ring_nf
  rw [Real.log_exp]
  calc a * Real.exp (Real.log p * (a - 1)) * (Real.exp 1 * Real.exp (Real.log p) * -Real.log p)
      = a * -Real.log p * (Real.exp (Real.log p * (a - 1)) *
          (Real.exp 1 * Real.exp (Real.log p))) := by ring
    _ = _ := by rw [this]

-- The uniform density on `(0, 1)`.
private theorem betaPDFReal_one_one' {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    betaPDFReal 1 1 x = 1 := by
  rw [betaPDFReal_shape_one one_pos hx.1 hx.2]
  simp

-- The local false discovery rate of the beta-uniform model at `p ∈ (0, 1)`.
private theorem localFdr_bumModel {lam a p : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (ha : 0 < a)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    (bumModel lam a hlam0 hlam1 ha).localFdr p = lam / (lam + (1 - lam) * (a * p ^ (a - 1))) := by
  rw [TwoGroupsModel.localFdr, mixtureDensity_bumModel hlam0 hlam1 ha hp, bumDensity]
  change lam * betaPDFReal 1 1 p / _ = _
  rw [betaPDFReal_one_one' hp, mul_one]
  ring_nf

/-- **For $0 < p < 1$ and every real $a$, the likelihood ratio $a p^{a - 1}$ of a Beta$(a, 1)$
alternative to the uniform null at $p$ is at most $-1/(e p \ln p)$, with equality exactly at
$a = -1/\ln p$.** Let $0 < p < 1$ and $a$ be real. Then

1. $a p^{a - 1} \le -1/(e p \ln p)$;
2. $a p^{a - 1} = -1/(e p \ln p)$ if and only if $a = -1/\ln p$;
3. $-1/\ln p > 0$;
4. $-1/\ln p \le 1$ if and only if $p \le 1/e$.

For $a > 0$, $a p^{a - 1}$ is the Beta$(a, 1)$ density at $p$.

Source: the bound $-e p \ln p$ on the likelihood ratio of the null to the alternative, over the
Beta$(\xi, 1)$ alternatives, is that of T. Sellke, M. J. Bayarri and J. O. Berger, *Calibration of p
values for testing precise null hypotheses*, The American Statistician 55 (2001), there for
$p < 1/e$. Derived here: the statement for every real $a$ and every $0 < p < 1$, with its proof. -/
theorem mul_rpow_le_calibration {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (a : ℝ) :
    a * p ^ (a - 1) ≤ -1 / (Real.exp 1 * p * Real.log p) ∧
      (a * p ^ (a - 1) = -1 / (Real.exp 1 * p * Real.log p) ↔ a = -1 / Real.log p) ∧
      0 < -1 / Real.log p ∧ (-1 / Real.log p ≤ 1 ↔ p ≤ Real.exp (-1)) := by
  have hL : Real.log p < 0 := Real.log_neg hp0 hp1
  have hLpos : 0 < -Real.log p := by linarith
  have hden : 0 < Real.exp 1 * p * (-Real.log p) := by positivity
  have hB : -1 / (Real.exp 1 * p * Real.log p) = 1 / (Real.exp 1 * p * (-Real.log p)) := by
    rw [show Real.exp 1 * p * (-Real.log p) = -(Real.exp 1 * p * Real.log p) by ring, div_neg,
      neg_div]
  have hval : a * p ^ (a - 1) =
      a * (-Real.log p) * Real.exp (1 - a * (-Real.log p)) / (Real.exp 1 * p * (-Real.log p)) := by
    rw [eq_div_iff hden.ne', mul_rpow_mul_eq hp0]
  obtain ⟨hle, heq⟩ := mul_exp_one_sub_le (a * (-Real.log p))
  rw [hB, hval]
  refine ⟨div_le_div_of_nonneg_right hle hden.le, ?_, div_pos_of_neg_of_neg (by norm_num) hL, ?_⟩
  · rw [div_left_inj₀ hden.ne', heq]
    constructor
    · intro h
      rw [eq_div_iff hL.ne]
      linarith
    · intro h
      rw [h, mul_neg, div_mul_eq_mul_div, neg_mul, one_mul, neg_div, neg_neg, div_self hL.ne]
  · rw [div_le_iff_of_neg hL, one_mul, ← Real.log_le_iff_le_exp hp0]

/-- **In the beta-uniform two-groups model with prior null probability $0 < \lambda < 1$ and any
shape $a > 0$, the local false discovery rate at a p-value $0 < p < 1$ is at least
$\lambda/(\lambda + (1 - \lambda) B(p))$, $B(p) = -1/(e p \ln p)$, with equality exactly at
$a = -1/\ln p$.** Let $0 < \lambda < 1$, $a > 0$ and $0 < p < 1$, and consider the two-groups model
whose case is null with probability $\lambda$, with p-value density $1$ on $(0, 1)$ for a null case
and $a x^{a - 1}$ for a non-null case. Let
$\mathrm{fdr}(p) = \lambda / (\lambda + (1 - \lambda) a p^{a - 1})$ be its local false discovery
rate at $p$. Then

1. $\mathrm{fdr}(p) \ge \lambda / (\lambda + (1 - \lambda) B(p))$;
2. equality holds in item 1 if and only if $a = -1/\ln p$.

The local false discovery rate of a two-groups model is a version of the conditional probability
that the case is null given its p-value, by the lemma of the two-groups model on conditional
expectations.

Source: the local false discovery rate as a conditional probability is the result of B. Efron, R.
Tibshirani, J. D. Storey and V. Tusher, *Empirical Bayes analysis of a microarray experiment*,
Journal of the American Statistical Association 96 (2001); the model is that of M. T. Dittrich, G.
W. Klau, A. Rosenwald, T. Dandekar and T. Müller, *Identifying functional modules in protein–protein
interaction networks: an integrated exact approach*, Bioinformatics 24 (2008); item 1 for
$\lambda = 1/2$ and $p < 1/e$ is in substance the calibration $(1 + (-e p \ln p)^{-1})^{-1}$ of T.
Sellke, M. J. Bayarri and J. O. Berger, *Calibration of p values for testing precise null
hypotheses*, The American Statistician 55 (2001). Derived here: the bound for every $\lambda$ and
$p$, and item 2. -/
theorem localFdr_bumModel_ge {lam a p : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (ha : 0 < a)
    (hp0 : 0 < p) (hp1 : p < 1) :
    let M := bumModel lam a hlam0.le hlam1.le ha
    lam / (lam + (1 - lam) * (-1 / (Real.exp 1 * p * Real.log p))) ≤ M.localFdr p ∧
    (M.localFdr p = lam / (lam + (1 - lam) * (-1 / (Real.exp 1 * p * Real.log p))) ↔
      a = -1 / Real.log p) := by
  intro M
  obtain ⟨hle, heq, -, -⟩ := mul_rpow_le_calibration hp0 hp1 a
  have hfdr : M.localFdr p = lam / (lam + (1 - lam) * (a * p ^ (a - 1))) :=
    localFdr_bumModel hlam0.le hlam1.le ha ⟨hp0, hp1⟩
  have hr : 0 < a * p ^ (a - 1) := mul_pos ha (Real.rpow_pos_of_pos hp0 _)
  have h1 : 0 < 1 - lam := by linarith
  have hd : 0 < lam + (1 - lam) * (a * p ^ (a - 1)) := by positivity
  refine ⟨?_, ?_⟩
  · rw [hfdr]
    exact div_le_div_of_nonneg_left hlam0.le hd (by nlinarith)
  · rw [hfdr, div_eq_div_iff hd.ne' (by nlinarith), ← heq]
    constructor
    · intro h
      have : lam * ((1 - lam) * (-1 / (Real.exp 1 * p * Real.log p))) =
          lam * ((1 - lam) * (a * p ^ (a - 1))) := by linarith
      have := mul_left_cancel₀ hlam0.ne' this
      exact (mul_left_cancel₀ h1.ne' this).symm
    · intro h
      rw [h]

/-- **For $f \ge 0$ nonincreasing and integrable on $(0, 1]$ with $\int_0^1 f \le 1$, $p f(p) \le 1$
for every $p \in (0, 1]$.** Let $f$ be a real function, nonnegative, nonincreasing and integrable on
$(0, 1]$, with $\int_{(0, 1]} f \le 1$, and let $0 < p \le 1$. Then $p f(p) \le 1$.

Source: derived here. -/
theorem mul_le_one_of_antitoneOn {f : ℝ → ℝ} (hf0 : ∀ x ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ f x)
    (hanti : AntitoneOn f (Set.Ioc 0 1)) (hint : IntegrableOn f (Set.Ioc 0 1))
    (h1 : ∫ x in Set.Ioc (0 : ℝ) 1, f x ≤ 1) {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) :
    p * f p ≤ 1 := by
  have hsub : Set.Ioc (0 : ℝ) p ⊆ Set.Ioc 0 1 := Set.Ioc_subset_Ioc_right hp.2
  -- `p f(p)` is at most the integral of `f` over `(0, p]`, where `f ≥ f(p)`.
  have h2 : f p * p ≤ ∫ x in Set.Ioc (0 : ℝ) p, f x := by
    have h := setIntegral_ge_of_const_le_real (c := f p) measurableSet_Ioc (by simp)
      (fun x hx => hanti (hsub hx) hp hx.2) (hint.mono_set hsub)
    rwa [Real.volume_real_Ioc_of_le hp.1.le, sub_zero] at h
  have h3 : ∫ x in Set.Ioc (0 : ℝ) p, f x ≤ ∫ x in Set.Ioc (0 : ℝ) 1, f x :=
    setIntegral_mono_set hint ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ hf0))
      (Filter.Eventually.of_forall hsub)
  linarith

/-- **In a two-groups model with null density $1$ on $(0, 1]$ and an alternative density
nonincreasing on $(0, 1]$, the local false discovery rate at $p \in (0, 1]$ is at least
$\pi_0/(\pi_0 + (1 - \pi_0)/p)$, $\pi_0$ the prior null probability.** Let a two-groups model have
prior null probability $\pi_0 \in [0, 1]$, null density $f_0$ and non-null density $f_1$, both
probability densities on the real line, with $f_0 = 1$ on $(0, 1]$ and $f_1$ nonincreasing on
$(0, 1]$. Let $\mathrm{fdr}(p) = \pi_0 f_0(p)/(\pi_0 f_0(p) + (1 - \pi_0) f_1(p))$, read as $0$ when
the denominator is $0$. Then $\mathrm{fdr}(p) \ge \pi_0/(\pi_0 + (1 - \pi_0)/p)$ for every
$p \in (0, 1]$.

Source: derived here, for the two-groups model of B. Efron, R. Tibshirani, J. D. Storey and V.
Tusher, *Empirical Bayes analysis of a microarray experiment*, Journal of the American Statistical
Association 96 (2001). -/
theorem localFdr_ge_of_antitoneOn (M : TwoGroupsModel)
    (hf₀ : ∀ x ∈ Set.Ioc (0 : ℝ) 1, M.f₀ x = 1) (hanti : AntitoneOn M.f₁ (Set.Ioc 0 1))
    {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) :
    M.π₀ / (M.π₀ + (1 - M.π₀) / p) ≤ M.localFdr p := by
  have hp0 := hp.1
  -- The alternative density at `p` is at most `1 / p`.
  have hint : ∫ x in Set.Ioc (0 : ℝ) 1, M.f₁ x ≤ 1 := by
    rw [← M.integral_f₁]
    exact setIntegral_le_integral M.integrable_f₁ (ae_of_all _ M.f₁_nonneg)
  have hf1 : p * M.f₁ p ≤ 1 := mul_le_one_of_antitoneOn (fun x _ => M.f₁_nonneg x) hanti
    M.integrable_f₁.integrableOn hint hp
  have hf1' : M.f₁ p ≤ 1 / p := by
    rw [le_div_iff₀ hp0]
    linarith
  have hπ := M.π₀_nonneg
  have hπ1 : 0 ≤ 1 - M.π₀ := by linarith [M.π₀_le_one]
  have hmix : M.mixtureDensity p = M.π₀ + (1 - M.π₀) * M.f₁ p := by
    rw [TwoGroupsModel.mixtureDensity, hf₀ p hp, mul_one]
  have hle : M.mixtureDensity p ≤ M.π₀ + (1 - M.π₀) / p := by
    rw [hmix, div_eq_mul_one_div]
    nlinarith
  rw [TwoGroupsModel.localFdr, hf₀ p hp, mul_one]
  rcases eq_or_lt_of_le (M.mixtureDensity_nonneg p) with h0 | hpos
  · -- A zero mixture density forces a zero prior null probability.
    have : M.π₀ = 0 := by
      have := M.f₁_nonneg p
      rw [hmix] at h0
      nlinarith
    rw [this]
    simp
  · exact div_le_div_of_nonneg_left hπ hpos hle

end MathlibExt.Probability.Statistics.PValueCalibration
