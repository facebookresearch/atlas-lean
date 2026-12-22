/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import MathlibExt.Probability.Quantile
import MathlibExt.Probability.Distributions.GaussianCdf

/-!
# Combining sequenced and imputed association statistics

A variant is tested in $n$ sequenced individuals, with statistic $Z^{\mathrm{seq}}$, and
separately in $m$ individuals whose genotypes are imputed, with statistic $Z^{\mathrm{imp}}$;
$r^2$ is the squared correlation between imputed dosage and true genotype and $\eta$ an effect
size. When the two statistics are independent with laws $N(\eta\sqrt n, 1)$ and
$N(\eta\sqrt{r^2 m}, 1)$, the sample-size weighted statistic
$Z_{nm} = c^{1/2} Z^{\mathrm{seq}} + (1 - c)^{1/2} Z^{\mathrm{imp}}$, with $c = n/(n + r^2 m)$
read as $0$ when $n + r^2 m = 0$, has law $N(\eta\sqrt{n + r^2 m}, 1)$. Among the combinations
$a Z^{\mathrm{seq}} + b Z^{\mathrm{imp}}$ with $a^2 + b^2 = 1$, it has the greatest mean when
$\eta \ge 0$ and the greatest absolute mean for every $\eta$. For $0 < \alpha \le 1$, the test
that rejects when $|Z_{nm}|$ exceeds the $(1 - \alpha/2)$-quantile $z_{1-\alpha/2}$ of the standard
normal law has level $\alpha$ and power
$1 - \int_{-z_{1-\alpha/2}}^{z_{1-\alpha/2}} \phi(u - \eta\sqrt{n + r^2 m})\,du$, where $\phi$ is
the standard normal density.

## Main results

* `combinedStatistic_effectiveSampleSize`: the law of $Z_{nm}$, the optimality of its weights,
  and the level and power of the two-sided test.

## References

* [C. Quick, P. Anugu, S. Musani et al., *Sequencing and imputation in GWAS: Cost-effective
  strategies to increase power and genomic coverage across diverse populations*
  (§2.3)][quick2020sequencing]
* The ATLAS roadmap page *Combining sequenced and imputed association statistics: effective
  sample size $n + r^2 m$*
-/

public section

namespace Domains.Biology.StatisticalGenetics.SequencedImputedMetaAnalysis

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

-- The law of `a X + b Y` for independent unit-variance Gaussian `X` and `Y`.
private theorem hasLaw_mul_add_mul {X Y : Ω → ℝ} {μX μY : ℝ}
    (hX : HasLaw X (gaussianReal μX 1) P) (hY : HasLaw Y (gaussianReal μY 1) P)
    (hXY : IndepFun X Y P) (a b : ℝ) :
    HasLaw (fun ω => a * X ω + b * Y ω)
      (gaussianReal (a * μX + b * μY) (a ^ 2 + b ^ 2).toNNReal) P := by
  have hind : IndepFun (fun ω => a * X ω) (fun ω => b * Y ω) P :=
    hXY.comp (measurable_const_mul a) (measurable_const_mul b)
  have h := hind.hasLaw_fun_add (gaussianReal_const_mul hX a) (gaussianReal_const_mul hY b)
  rw [gaussianReal_conv_gaussianReal] at h
  convert h using 2
  apply NNReal.eq
  rw [Real.coe_toNNReal _ (by positivity)]
  simp only [NNReal.coe_add, mul_one, NNReal.coe_mk]

-- The probability that a unit-variance Gaussian variable exceeds `z ≥ 0` in absolute value.
private theorem measureReal_lt_abs {X : Ω → ℝ} {μ : ℝ} (hX : HasLaw X (gaussianReal μ 1) P)
    {z : ℝ} (hz : 0 ≤ z) :
    P.real {ω | z < |X ω|} = 1 - ∫ u in -z..z, gaussianPDFReal 0 1 (u - μ) := by
  have hmeas : MeasurableSet {x : ℝ | z < |x|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  rw [hX.measureReal_eq hmeas]
  have hcompl : {x : ℝ | z < |x|} = (Set.Icc (-z) z)ᶜ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_Icc, ← abs_le, not_le]
  rw [hcompl, measureReal_compl measurableSet_Icc, probReal_univ]
  congr 1
  rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg fun _ => gaussianPDFReal_nonneg _ _ _),
    intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
  rw [gaussianPDFReal_sub, zero_add]

-- The two-sided standard normal quantile `z = z_{1-α/2}` is nonnegative for `0 < α ≤ 1`, and the
-- standard normal density integrates to `1 - α` over `[-z, z]`.
private theorem quantile_nonneg_and_integral {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    0 ≤ cdfQuantile (gaussianReal 0 1) (1 - α / 2) ∧
      ∫ u in -cdfQuantile (gaussianReal 0 1) (1 - α / 2)..cdfQuantile (gaussianReal 0 1)
        (1 - α / 2), gaussianPDFReal 0 1 u = 1 - α := by
  set z := cdfQuantile (gaussianReal 0 1) (1 - α / 2)
  have hcdf : cdf (gaussianReal 0 1) z = 1 - α / 2 :=
    cdf_cdfQuantile_eq_of_continuous _ (continuous_cdf_gaussianReal 0 one_ne_zero)
      ⟨by linarith, by linarith⟩
  refine ⟨?_, ?_⟩
  · rw [← (strictMono_cdf_gaussianReal 0 one_ne_zero).le_iff_le, cdf_gaussianReal_zero, hcdf]
    linarith
  · have hint : IntervalIntegrable (gaussianPDFReal 0 1) MeasureTheory.volume (-z) z :=
      (integrable_gaussianPDFReal 0 1).intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hasDerivAt_stdNormal_cdf x) hint]
    simp only [cdf_gaussianReal_neg, hcdf]
    ring

/-- **Effective sample size of the combined sequenced and imputed statistic.** Let $n$ and $m$ be
natural numbers (the numbers of sequenced and of imputed individuals), let $r$ and $\eta$ be real
numbers ($r^2$ is the squared correlation between imputed dosage and true genotype and $\eta$ an
effect size), and let $Z^{\mathrm{seq}}$ and $Z^{\mathrm{imp}}$ be independent real random
variables under a measure $P$, with laws $N(\eta\sqrt n, 1)$ and $N(\eta\sqrt{r^2 m}, 1)$. Let
$c = n/(n + r^2 m)$, read as $0$ when $n + r^2 m = 0$, and let
$Z_{nm} = c^{1/2} Z^{\mathrm{seq}} + (1 - c)^{1/2} Z^{\mathrm{imp}}$. Write $E$ for the
expectation under $P$. Then:

1. $Z_{nm}$ has law $N(\eta\sqrt{n + r^2 m}, 1)$;
2. if $\eta \ge 0$, then $E[Z_{nm}]$ is the greatest of the values
   $E[a Z^{\mathrm{seq}} + b Z^{\mathrm{imp}}]$ over real $a$ and $b$ with $a^2 + b^2 = 1$;
3. for every $\eta$, $|E[Z_{nm}]|$ is the greatest of the values
   $|E[a Z^{\mathrm{seq}} + b Z^{\mathrm{imp}}]|$ over the same $a$ and $b$;
4. for every level $\alpha$ with $0 < \alpha \le 1$, let $z_{1-\alpha/2}$ be the
   $(1 - \alpha/2)$-quantile of the standard normal law and $\phi(u) = e^{-u^2/2}/\sqrt{2\pi}$ its
   density; the probability
   that $|Z_{nm}| > z_{1-\alpha/2}$ (the power of the two-sided level-$\alpha$ test based on
   $Z_{nm}$) is $1 - \int_{-z_{1-\alpha/2}}^{z_{1-\alpha/2}} \phi(u - \eta\sqrt{n + r^2 m})\,du$,
   and this probability is $\alpha$ when $\eta = 0$.

Source: [C. Quick, P. Anugu, S. Musani et al., *Sequencing and imputation in GWAS: Cost-effective
strategies to increase power and genomic coverage across diverse populations*
(§2.3)][quick2020sequencing] defines $c$ and $Z_{nm}$ for $n$ sequenced and $m$ imputed
participants and states that $Z_{nm} - \eta\sqrt{n + r^2 m}$ is asymptotically standard normal.
The exact normal model and items 1 to 4 are from the ATLAS roadmap page *Combining sequenced and
imputed association statistics: effective sample size $n + r^2 m$*, which states them for
$r^2 \in (0, 1]$ and item 2 for $\eta > 0$. The proofs are derived here. -/
theorem combinedStatistic_effectiveSampleSize (n m : ℕ) (r η : ℝ) {Zseq Zimp Znm : Ω → ℝ}
    (hseq : HasLaw Zseq (gaussianReal (η * √n) 1) P)
    (himp : HasLaw Zimp (gaussianReal (η * √(r ^ 2 * m)) 1) P)
    (hindep : IndepFun Zseq Zimp P)
    (hZnm : ∀ ω, Znm ω =
      √(n / (n + r ^ 2 * m)) * Zseq ω + √(1 - n / (n + r ^ 2 * m)) * Zimp ω) :
    HasLaw Znm (gaussianReal (η * √(n + r ^ 2 * m)) 1) P ∧
      (0 ≤ η → IsGreatest
        {x | ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧ ∫ ω, (a * Zseq ω + b * Zimp ω) ∂P = x}
        (∫ ω, Znm ω ∂P)) ∧
      IsGreatest
        {x | ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧ |∫ ω, (a * Zseq ω + b * Zimp ω) ∂P| = x}
        |∫ ω, Znm ω ∂P| ∧
      ∀ α : ℝ, 0 < α → α ≤ 1 →
        P.real {ω | cdfQuantile (gaussianReal 0 1) (1 - α / 2) < |Znm ω|} =
            1 - ∫ u in -cdfQuantile (gaussianReal 0 1) (1 - α / 2)..cdfQuantile
              (gaussianReal 0 1) (1 - α / 2), gaussianPDFReal 0 1 (u - η * √(n + r ^ 2 * m)) ∧
          (η = 0 → P.real {ω | cdfQuantile (gaussianReal 0 1) (1 - α / 2) < |Znm ω|} = α) := by
  set N : ℝ := n + r ^ 2 * m with hNdef
  set c : ℝ := n / N with hcdef
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hrm0 : 0 ≤ r ^ 2 * m := by positivity
  have hN0 : 0 ≤ N := add_nonneg hn0 hrm0
  have hc0 : 0 ≤ c := div_nonneg hn0 hN0
  have hc1 : c ≤ 1 := div_le_one_of_le₀ (le_add_of_nonneg_right hrm0) hN0
  have hc1' : 0 ≤ 1 - c := sub_nonneg.2 hc1
  -- the mean of the combined statistic
  have hkey : √c * √n + √(1 - c) * √(r ^ 2 * m) = √N := by
    rcases hN0.eq_or_lt with hN | hN
    · have hn : (n : ℝ) = 0 := by linarith
      have hrm : r ^ 2 * m = 0 := by linarith
      have hc : c = 0 := by rw [hcdef, ← hN, div_zero]
      rw [hc, hn, hrm, ← hN]
      simp
    · have h1c : 1 - c = r ^ 2 * m / N := by
        rw [hcdef]
        field_simp
        rw [hNdef]
        ring
      rw [h1c, hcdef, Real.sqrt_div' _ hN0, Real.sqrt_div' _ hN0, div_mul_eq_mul_div,
        div_mul_eq_mul_div, ← add_div, Real.mul_self_sqrt hn0, Real.mul_self_sqrt hrm0,
        ← hNdef, Real.div_sqrt]
  have hlaw (a b : ℝ) := hasLaw_mul_add_mul hseq himp hindep a b
  have hmean (a b : ℝ) :
      ∫ ω, (a * Zseq ω + b * Zimp ω) ∂P = η * (a * √n + b * √(r ^ 2 * m)) := by
    rw [(hlaw a b).integral_eq, integral_id_gaussianReal]
    ring
  have hweights : √c ^ 2 + √(1 - c) ^ 2 = 1 := by
    rw [Real.sq_sqrt hc0, Real.sq_sqrt hc1']
    ring
  have hZfun : Znm = fun ω => √c * Zseq ω + √(1 - c) * Zimp ω := funext hZnm
  have hZlaw : HasLaw Znm (gaussianReal (η * √N) 1) P := by
    rw [hZfun]
    convert hlaw (√c) (√(1 - c)) using 2
    · rw [← hkey]
      ring
    · rw [hweights, Real.toNNReal_one]
  have hZmean : ∫ ω, Znm ω ∂P = η * √N := by
    rw [hZlaw.integral_eq, integral_id_gaussianReal]
  -- Cauchy–Schwarz for the weights
  have hcs (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) : |a * √n + b * √(r ^ 2 * m)| ≤ √N := by
    apply Real.abs_le_sqrt
    have h1 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn0
    have h2 : √(r ^ 2 * m) ^ 2 = r ^ 2 * m := Real.sq_sqrt hrm0
    calc (a * √n + b * √(r ^ 2 * m)) ^ 2
        ≤ (a ^ 2 + b ^ 2) * (√(n : ℝ) ^ 2 + √(r ^ 2 * m) ^ 2) := by
          nlinarith [sq_nonneg (a * √(r ^ 2 * m) - b * √n)]
      _ = N := by rw [hab, h1, h2, hNdef, one_mul]
  refine ⟨hZlaw, fun hη => ⟨⟨√c, √(1 - c), hweights, by simp only [hZnm]⟩, ?_⟩,
    ⟨⟨√c, √(1 - c), hweights, by simp only [hZnm]⟩, ?_⟩, fun α hα0 hα1 => ?_⟩
  · rintro x ⟨a, b, hab, rfl⟩
    rw [hmean, hZmean]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hcs a b hab)) hη
  · rintro x ⟨a, b, hab, rfl⟩
    rw [hmean, hZmean, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg N)]
    exact mul_le_mul_of_nonneg_left (hcs a b hab) (abs_nonneg η)
  · obtain ⟨hz0, hint⟩ := quantile_nonneg_and_integral hα0 hα1
    have hpow := measureReal_lt_abs hZlaw hz0
    refine ⟨hpow, fun hη0 => ?_⟩
    rw [hpow, hη0, zero_mul]
    simp only [sub_zero]
    rw [hint]
    ring

end Domains.Biology.StatisticalGenetics.SequencedImputedMetaAnalysis
