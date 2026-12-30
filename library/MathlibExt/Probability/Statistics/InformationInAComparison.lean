/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.FisherInformation
public import MathlibExt.Probability.Statistics.MLEAsymptoticNormality
public import MathlibExt.Probability.Distributions.GaussianCdf
import MathlibExt.Complexity.GaussianThresholdFisherMaximum
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Two graders or one comparison?

Two answers can be graded by two raters, one answer each, who use the scale differently; or one
rater can compare them and only say which is better. Which tells more about the difference
$\Delta$ in quality of the two answers?

Both observations carry noise $\varepsilon$, normal with mean $0$ and variance $v > 0$. The
comparison tells whether $\Delta + \varepsilon > 0$. Each grader also adds an offset of its own,
normal with mean $0$ and variance $r$, the offsets being independent of each other and of the noise,
and the difference of the two grades is taken to be normal with mean $\Delta$ and variance $v + 2r$.
Information here is Fisher information about $\Delta$.

* `comparisonLaw`: the law of the comparison on the outcomes yes and no.
* `comparison_information`: for $v > 0$ the comparison has the Fisher information
  $\varphi(x)^2/(v\,\Phi(x)(1 - \Phi(x)))$ with $x = \Delta/\sqrt v$, where $\varphi$ and $\Phi$
  are the standard normal density and distribution function.
* `comparison_information_le`: for $v > 0$ this is at most $2/(\pi v)$, with equality exactly when
  $\Delta = 0$.
* `two_graders_or_one_comparison`: for $v > 0$ and $r \ge 0$ the difference of the two grades has
  the Fisher information $1/(v + 2r)$; if $r \le (\pi/2 - 1)v/2$ it has at least the information of
  the comparison at every $\Delta$, and if $r > (\pi/2 - 1)v/2$ the comparison has more at
  $\Delta = 0$.

**Reading.** Fisher information measures how precisely $\Delta$ can be estimated: by the Cramér–Rao
inequality, proved in `FisherInformation`, an unbiased estimate from one observation has a variance
of at least its inverse, under the conditions stated there. A comparison throws away how much better
an answer is. At equal quality the comparison carries more information than the grade difference
exactly when $r > (\pi/2 - 1)v/2$.

Nothing is claimed for other laws of the noise, ties, the time a rater needs or offsets that can
be estimated and removed.
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.InformationInAComparison

open MeasureTheory ProbabilityTheory Real Set MathlibExt.Probability.Statistics.FisherInformation
  MathlibExt.Probability.Statistics.MLEAsymptoticNormality
open scoped NNReal

/-- **Law of a comparison.** For a number $v \ge 0$ and a real number $\Delta$, the weight of the
outcome yes is the probability that a normal variable with mean $\Delta$ and variance $v$ is
positive, and the weight of the outcome no the probability that it is at most $0$; for $v = 0$ the
normal law is the point mass at $\Delta$.

Source: introduced here. -/
noncomputable def comparisonLaw (v : ℝ≥0) (Δ : ℝ) (b : Bool) : ℝ :=
  if b then (gaussianReal Δ v).real (Set.Ioi 0) else (gaussianReal Δ v).real (Set.Iic 0)

-- The two values of the law of a comparison through the standard normal distribution function.
private theorem comparisonLaw_eq {v : ℝ≥0} (hv : v ≠ 0) (Δ : ℝ) :
    comparisonLaw v Δ true = cdf (gaussianReal 0 1) (Δ / √v) ∧
      comparisonLaw v Δ false = 1 - cdf (gaussianReal 0 1) (Δ / √v) := by
  have hfalse : comparisonLaw v Δ false = 1 - cdf (gaussianReal 0 1) (Δ / √v) := by
    simp only [comparisonLaw, Bool.false_eq_true, ↓reduceIte]
    rw [← cdf_eq_real, cdf_gaussianReal_eq_std Δ 0 hv, zero_sub, neg_div, cdf_gaussianReal_neg]
  refine ⟨?_, hfalse⟩
  have hsum : comparisonLaw v Δ true + comparisonLaw v Δ false = 1 := by
    simp only [comparisonLaw, ↓reduceIte, Bool.false_eq_true]
    rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
    ring
  linarith

-- The standard normal distribution function is positive.
private theorem cdf_pos (t : ℝ) : 0 < cdf (gaussianReal 0 1) t :=
  lt_of_le_of_lt (cdf_nonneg _ _)
    (strictMono_cdf_gaussianReal 0 (v := 1) one_ne_zero (by linarith : t - 1 < t))

-- The standard normal distribution function is below one.
private theorem one_sub_cdf_pos (t : ℝ) : 0 < 1 - cdf (gaussianReal 0 1) t := by
  rw [← cdf_gaussianReal_neg]
  exact cdf_pos _

/-- **For noise of variance $v > 0$, the comparison that tells whether $\Delta + \varepsilon > 0$,
with $\varepsilon$ normal of mean $0$ and variance $v$, has the Fisher information
$\varphi(x)^2/(v\,\Phi(x)(1 - \Phi(x)))$ about $\Delta$, where $x = \Delta/\sqrt v$ and $\varphi$,
$\Phi$ are the standard normal density and distribution function.** Let $\varphi$ and $\Phi$ be the
density and the distribution function of the standard normal law. A comparison tells whether
$\Delta + \varepsilon > 0$, where $\varepsilon$ is normal with mean $0$ and variance $v$: it says
yes with probability $p_\Delta(\mathrm{yes}) = P(\Delta + \varepsilon > 0)$ and no with probability
$p_\Delta(\mathrm{no}) = P(\Delta + \varepsilon \le 0)$. Its Fisher information about $\Delta$ is
$I(\Delta) = \sum_b (\partial_\Delta p_\Delta(b))^2/p_\Delta(b)$, the sum over the two outcomes. Let
$v > 0$. Then for every real $\Delta$, with $x = \Delta/\sqrt v$,

$$I(\Delta) = \frac{\varphi(x)^2}{v\,\Phi(x)\,(1 - \Phi(x))}.$$

Source: derived here. -/
theorem comparison_information {v : ℝ≥0} (hv : v ≠ 0) (Δ : ℝ) :
    fisherInformation Measure.count (comparisonLaw v) Δ =
      gaussianPDFReal 0 1 (Δ / √v) ^ 2 /
        (v * (cdf (gaussianReal 0 1) (Δ / √v) * (1 - cdf (gaussianReal 0 1) (Δ / √v)))) := by
  have hvpos : (0 : ℝ) < v := by positivity
  have hsq : (0 : ℝ) < √v := Real.sqrt_pos.2 hvpos
  have hd : HasDerivAt (fun θ => cdf (gaussianReal 0 1) (θ / √v))
      (gaussianPDFReal 0 1 (Δ / √v) * (1 / √v)) Δ := by
    have := (hasDerivAt_stdNormal_cdf (Δ / √v)).comp Δ ((hasDerivAt_id Δ).div_const √v)
    simpa [Function.comp_def] using this
  have htrue : (fun θ => comparisonLaw v θ true) = fun θ => cdf (gaussianReal 0 1) (θ / √v) :=
    funext fun θ => (comparisonLaw_eq hv θ).1
  have hfalse :
      (fun θ => comparisonLaw v θ false) = fun θ => 1 - cdf (gaussianReal 0 1) (θ / √v) :=
    funext fun θ => (comparisonLaw_eq hv θ).2
  have hdt :
      deriv (fun θ => comparisonLaw v θ true) Δ = gaussianPDFReal 0 1 (Δ / √v) * (1 / √v) := by
    rw [htrue]; exact hd.deriv
  have hdf : deriv (fun θ => comparisonLaw v θ false) Δ =
      -(gaussianPDFReal 0 1 (Δ / √v) * (1 / √v)) := by
    rw [hfalse]; exact (hd.const_sub 1).deriv
  rw [fisherInformation, integral_count, Fintype.sum_bool, hdt, hdf, (comparisonLaw_eq hv Δ).1,
    (comparisonLaw_eq hv Δ).2]
  have h1 := cdf_pos (Δ / √v)
  have h2 := one_sub_cdf_pos (Δ / √v)
  have hv' : (√v : ℝ) ^ 2 = v := Real.sq_sqrt hvpos.le
  generalize cdf (gaussianReal 0 1) (Δ / √v) = q at h1 h2 ⊢
  generalize gaussianPDFReal 0 1 (Δ / √v) = a
  field_simp
  rw [hv']
  ring

/-! ### At most `2/π`, with equality only at `0` -/

-- Moving the mean of a Gaussian density with variance `1` from `-t` to `t`.
private theorem gaussianPDFReal_shift (t y : ℝ) :
    gaussianPDFReal t 1 y = rexp (2 * t * y) * gaussianPDFReal (-t) 1 y := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one]
  rw [mul_left_comm, ← exp_add]
  congr 2
  ring

-- The product of the Gaussian densities with means `t` and `-t` and variance `1`.
private theorem gaussianPDFReal_mul_neg (t y : ℝ) :
    gaussianPDFReal t 1 y * gaussianPDFReal (-t) 1 y =
      (rexp (-t ^ 2 / 2) * gaussianPDFReal 0 1 y) ^ 2 := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  have e : rexp (-(y - t) ^ 2 / 2) * rexp (-(y - -t) ^ 2 / 2) =
      (rexp (-t ^ 2 / 2) * rexp (-y ^ 2 / 2)) ^ 2 := by
    rw [← exp_add, mul_pow, ← exp_nat_mul, ← exp_nat_mul, ← exp_add]
    congr 1
    push_cast
    ring
  calc (√(2 * π))⁻¹ * rexp (-(y - t) ^ 2 / 2) * ((√(2 * π))⁻¹ * rexp (-(y - -t) ^ 2 / 2))
      _ = (√(2 * π))⁻¹ ^ 2 * (rexp (-(y - t) ^ 2 / 2) * rexp (-(y - -t) ^ 2 / 2)) := by ring
      _ = (√(2 * π))⁻¹ ^ 2 * (rexp (-t ^ 2 / 2) * rexp (-y ^ 2 / 2)) ^ 2 := by rw [e]
      _ = _ := by ring

-- The square of the standard Gaussian density.
private theorem gaussianPDFReal_sq (t : ℝ) :
    gaussianPDFReal 0 1 t ^ 2 = rexp (-t ^ 2) / (2 * π) := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), ← exp_nat_mul]
  field_simp
  congr 1
  push_cast
  ring

-- The Gaussian density with mean `m` and variance `1` integrates to `Φ(-m)` over `(-∞, 0]`.
private theorem setIntegral_gaussianPDFReal (m : ℝ) :
    ∫ y in Iic 0, gaussianPDFReal m 1 y = cdf (gaussianReal 0 1) (-m) := by
  rw [← show cdf (gaussianReal m 1) 0 = cdf (gaussianReal 0 1) (-m) by
    simpa using cdf_gaussianReal_eq_std m 0 (v := 1) one_ne_zero]
  rw [cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral m one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic
      (fun x _ => gaussianPDFReal_nonneg _ _ _))]

-- A strict form of the Gaussian overlap inequality `Φ(t)(1 - Φ(t)) ≥ e^{-t²}/4` for `t ≠ 0`.
private theorem overlap_lt {t : ℝ} (ht : t ≠ 0) :
    rexp (-t ^ 2) / 4 < cdf (gaussianReal 0 1) t * (1 - cdf (gaussianReal 0 1) t) := by
  obtain ⟨a, ha⟩ : ∃ a, cdf (gaussianReal 0 1) t = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, cdf (gaussianReal 0 1) (-t) = b := ⟨_, rfl⟩
  have ha0 : 0 < a := ha ▸ cdf_pos t
  have hb0 : 0 < b := hb ▸ cdf_pos (-t)
  have hab : 1 - a = b := by rw [← ha, ← hb, cdf_gaussianReal_neg]
  rw [ha, hab]
  obtain ⟨c, hc⟩ : ∃ c, rexp (-t ^ 2 / 2) = c := ⟨_, rfl⟩
  have hc0 : 0 < c := hc ▸ exp_pos _
  have hc2 : c ^ 2 = rexp (-t ^ 2) := by
    rw [← hc, ← exp_nat_mul]; congr 1; push_cast; ring
  obtain ⟨s, hs⟩ : ∃ s, √(a * b) = s := ⟨_, rfl⟩
  have hs2 : s ^ 2 = a * b := hs ▸ Real.sq_sqrt (by positivity)
  have hs0 : 0 < s := hs ▸ Real.sqrt_pos.2 (by positivity)
  set h : ℝ → ℝ := fun y => a * gaussianPDFReal t 1 y + b * gaussianPDFReal (-t) 1 y -
    2 * s * c * gaussianPDFReal 0 1 y with hh
  -- pointwise: `u + w ≥ 2z` with `z² = uw`, strictly when `u ≠ w`
  have hpt : ∀ y, 0 ≤ h y ∧ (a * gaussianPDFReal t 1 y ≠ b * gaussianPDFReal (-t) 1 y →
      0 < h y) := by
    intro y
    have hu := gaussianPDFReal_pos t 1 y one_ne_zero
    have hw := gaussianPDFReal_pos (-t) 1 y one_ne_zero
    have hz := gaussianPDFReal_pos 0 1 y one_ne_zero
    have hprod := gaussianPDFReal_mul_neg t y
    rw [hc] at hprod
    have hzz : (s * c * gaussianPDFReal 0 1 y) ^ 2 =
        (a * gaussianPDFReal t 1 y) * (b * gaussianPDFReal (-t) 1 y) := by
      rw [mul_pow, mul_pow, hs2]
      have : (c * gaussianPDFReal 0 1 y) ^ 2 = c ^ 2 * gaussianPDFReal 0 1 y ^ 2 := mul_pow _ _ _
      nlinarith [hprod]
    have hzpos : 0 < s * c * gaussianPDFReal 0 1 y := by positivity
    have hsum : 0 < a * gaussianPDFReal t 1 y + b * gaussianPDFReal (-t) 1 y +
        2 * (s * c * gaussianPDFReal 0 1 y) := by positivity
    have key : h y * (a * gaussianPDFReal t 1 y + b * gaussianPDFReal (-t) 1 y +
        2 * (s * c * gaussianPDFReal 0 1 y)) =
        (a * gaussianPDFReal t 1 y - b * gaussianPDFReal (-t) 1 y) ^ 2 := by
      simp only [hh]
      nlinarith [hzz]
    refine ⟨?_, fun hne => ?_⟩
    · by_contra hneg
      push Not at hneg
      nlinarith [sq_nonneg (a * gaussianPDFReal t 1 y - b * gaussianPDFReal (-t) 1 y)]
    · have : 0 < (a * gaussianPDFReal t 1 y - b * gaussianPDFReal (-t) 1 y) ^ 2 :=
        lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 hne)))
      by_contra hneg
      push Not at hneg
      nlinarith
  -- the integral over `(-∞, 0]`
  have hI : ∀ m : ℝ, IntegrableOn (gaussianPDFReal m 1) (Iic 0) :=
    fun m => (integrable_gaussianPDFReal m 1).integrableOn
  have hIa : IntegrableOn (fun y => a * gaussianPDFReal t 1 y) (Iic 0) := (hI t).const_mul a
  have hIb : IntegrableOn (fun y => b * gaussianPDFReal (-t) 1 y) (Iic 0) := (hI (-t)).const_mul b
  have hIc : IntegrableOn (fun y => 2 * s * c * gaussianPDFReal 0 1 y) (Iic 0) :=
    (hI 0).const_mul _
  have hIab : IntegrableOn (fun y => a * gaussianPDFReal t 1 y + b * gaussianPDFReal (-t) 1 y)
      (Iic 0) := hIa.add hIb
  have hint : ∫ y in Iic 0, h y = 2 * a * b - s * c := by
    simp only [hh]
    rw [integral_sub hIab hIc, integral_add hIa hIb, integral_const_mul,
      integral_const_mul, integral_const_mul, setIntegral_gaussianPDFReal,
      setIntegral_gaussianPDFReal, setIntegral_gaussianPDFReal, neg_neg, neg_zero,
      cdf_gaussianReal_zero, hb, ha]
    ring
  -- the integrand is positive near `-1` or near `-2`
  have hcont : Continuous h := by
    simp only [hh, gaussianPDFReal]
    fun_prop
  have hne : ∃ y < 0, a * gaussianPDFReal t 1 y ≠ b * gaussianPDFReal (-t) 1 y := by
    by_contra hcon
    push Not at hcon
    have e1 := hcon (-1) (by norm_num)
    have e2 := hcon (-2) (by norm_num)
    rw [gaussianPDFReal_shift] at e1 e2
    have p1 := gaussianPDFReal_pos (-t) 1 (-1) one_ne_zero
    have p2 := gaussianPDFReal_pos (-t) 1 (-2) one_ne_zero
    have f1 : a * rexp (2 * t * -1) = b := by
      have := e1; rw [← mul_assoc] at this; exact mul_right_cancel₀ p1.ne' this
    have f2 : a * rexp (2 * t * -2) = b := by
      have := e2; rw [← mul_assoc] at this; exact mul_right_cancel₀ p2.ne' this
    have : rexp (2 * t * -1) = rexp (2 * t * -2) := mul_left_cancel₀ ha0.ne' (f1.trans f2.symm)
    have := exp_injective this
    exact ht (by linarith)
  obtain ⟨y₁, hy₁, hy₁ne⟩ := hne
  have hpos : 0 < ∫ y in Iic 0, h y := by
    have hint_h : Integrable h (volume.restrict (Iic 0)) := hIab.sub hIc
    rw [integral_pos_iff_support_of_nonneg (fun y => (hpt y).1) hint_h,
      Measure.restrict_apply' measurableSet_Iic]
    have hU : IsOpen ({y | 0 < h y} ∩ Iio 0) :=
      (isOpen_lt continuous_const hcont).inter isOpen_Iio
    have hUpos : 0 < volume ({y | 0 < h y} ∩ Iio 0) :=
      hU.measure_pos volume ⟨y₁, (hpt y₁).2 hy₁ne, hy₁⟩
    refine lt_of_lt_of_le hUpos (measure_mono fun y hy => ⟨(ne_of_gt hy.1), le_of_lt hy.2⟩)
  -- conclusion
  have hlt : c < 2 * s := by nlinarith
  have : c ^ 2 < (2 * s) ^ 2 := pow_lt_pow_left₀ hlt hc0.le (by norm_num)
  rw [← hc2]
  nlinarith

/-- **For noise of variance $v > 0$, the Fisher information about $\Delta$ of the comparison that
tells whether $\Delta + \varepsilon > 0$, with $\varepsilon$ normal of mean $0$ and variance $v$, is
at most $2/(\pi v)$, with equality exactly when $\Delta = 0$.** Let $\varphi$ and $\Phi$ be the
density and the distribution function of the standard normal law. A comparison tells whether
$\Delta + \varepsilon > 0$, where $\varepsilon$ is normal with mean $0$ and variance $v$: it says
yes with probability $p_\Delta(\mathrm{yes}) = P(\Delta + \varepsilon > 0)$ and no with probability
$p_\Delta(\mathrm{no}) = P(\Delta + \varepsilon \le 0)$. Its Fisher information about $\Delta$ is
$I(\Delta) = \sum_b (\partial_\Delta p_\Delta(b))^2/p_\Delta(b)$, the sum over the two outcomes. Let
$v > 0$. Then for every real $\Delta$:

1. $I(\Delta) \le 2/(\pi v)$;
2. $I(\Delta) = 2/(\pi v)$ if and only if $\Delta = 0$.

Source: derived here; for $v = 1$ item 1 is the bound of the library on the Fisher information of
one threshold bit of a normal observation, rescaled here to the variance $v$. -/
theorem comparison_information_le {v : ℝ≥0} (hv : v ≠ 0) (Δ : ℝ) :
    fisherInformation Measure.count (comparisonLaw v) Δ ≤ 2 / (π * v) ∧
      (fisherInformation Measure.count (comparisonLaw v) Δ = 2 / (π * v) ↔ Δ = 0) := by
  have hvpos : (0 : ℝ) < v := by positivity
  have hsq : (0 : ℝ) < √v := Real.sqrt_pos.2 hvpos
  have hmax := MathlibExt.Probability.gaussian_threshold_fisher_maximum
  dsimp only at hmax
  have hov := (hmax.1 (Δ / √v)).1
  rw [comparison_information hv, gaussianPDFReal_sq]
  have h1 := cdf_pos (Δ / √v)
  have h2 := one_sub_cdf_pos (Δ / √v)
  generalize hq : cdf (gaussianReal 0 1) (Δ / √v) = q at h1 h2 hov
  have hpi := pi_pos
  have hden : 0 < (v : ℝ) * (q * (1 - q)) := by positivity
  have hle : rexp (-(Δ / √v) ^ 2) / (2 * π) / (v * (q * (1 - q))) ≤ 2 / (π * v) := by
    rw [div_le_div_iff₀ hden (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hov (by positivity : (0 : ℝ) ≤ 8 * π * v * π)]
  refine ⟨hle, fun heq => ?_, fun h0 => ?_⟩
  · by_contra hΔ
    have ht : Δ / √v ≠ 0 := div_ne_zero hΔ hsq.ne'
    have hlt := overlap_lt ht
    rw [hq] at hlt
    have : rexp (-(Δ / √v) ^ 2) / (2 * π) / (v * (q * (1 - q))) < 2 / (π * v) := by
      rw [div_lt_div_iff₀ hden (by positivity), div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [mul_lt_mul_of_pos_left hlt (by positivity : (0 : ℝ) < 8 * π * v * π)]
    exact absurd heq this.ne
  · subst h0
    rw [zero_div, cdf_gaussianReal_zero] at hq
    subst hq
    norm_num
    field_simp
    ring

/-! ### Two graders or one comparison -/

/-- **For noise of variance $v > 0$ and rater offsets of variance $r \ge 0$, the difference of two
grades, normal with mean $\Delta$ and variance $v + 2r$, has the Fisher information $1/(v + 2r)$
about $\Delta$; if $r \le (\pi/2 - 1)v/2$ it has at least the Fisher information of one comparison
that tells whether $\Delta + \varepsilon > 0$, with $\varepsilon$ normal of mean $0$ and variance
$v$, at every $\Delta$, and if $r > (\pi/2 - 1)v/2$ it has less than the comparison at $\Delta =
0$.** Two answers differ in quality by $\Delta$. Two raters grade one answer each. The noise in the
difference of the two grades has variance $v$, as in the comparison, and each rater adds an offset
of its own, normal with mean $0$ and variance $r$, independent of each other and of the noise; the
difference of the two grades is then taken to be normal with mean $\Delta$ and variance $v + 2r$.
One rater who compares the two answers has no offset in the difference, and the comparison tells
whether $\Delta + \varepsilon > 0$, with $\varepsilon$ normal of mean $0$ and variance $v$: it says
yes with probability $P(\Delta + \varepsilon > 0)$ and no with probability $P(\Delta + \varepsilon
\le 0)$. For a family of laws $p_\Delta$ on two outcomes, its Fisher information about $\Delta$ is
$\sum_b (\partial_\Delta p_\Delta(b))^2 / p_\Delta(b)$, and for a family of densities $f_\Delta$ on
the real line it is $\int (\partial_\Delta f_\Delta(x))^2 / f_\Delta(x)\,dx$. Let $G(\Delta)$ be the
Fisher information of the difference of the grades and $I(\Delta)$ that of the comparison, and let
$v > 0$ and $r \ge 0$. Then:

1. $G(\Delta) = 1/(v + 2r)$ for every real $\Delta$;
2. if $r \le (\pi/2 - 1)v/2$, then $I(\Delta) \le G(\Delta)$ for every real $\Delta$;
3. if $r > (\pi/2 - 1)v/2$, then $G(0) < I(0)$.

Source: derived here; item 1 is the formula of the library for the Fisher information of a normal
law about its mean. -/
theorem two_graders_or_one_comparison {v r : ℝ≥0} (hv : v ≠ 0) :
    (∀ Δ, fisherInformation volume (fun θ x => gaussianPDFReal θ (v + 2 * r) x) Δ =
        1 / (v + 2 * r : ℝ)) ∧
      ((r : ℝ) ≤ (π / 2 - 1) * v / 2 → ∀ Δ,
        fisherInformation Measure.count (comparisonLaw v) Δ ≤
          fisherInformation volume (fun θ x => gaussianPDFReal θ (v + 2 * r) x) Δ) ∧
      ((π / 2 - 1) * v / 2 < r →
        fisherInformation volume (fun θ x => gaussianPDFReal θ (v + 2 * r) x) 0 <
          fisherInformation Measure.count (comparisonLaw v) 0) := by
  have hvpos : (0 : ℝ) < v := by positivity
  have hw : v + 2 * r ≠ 0 := by
    intro h
    have : ((v + 2 * r : ℝ≥0) : ℝ) = 0 := by rw [h]; rfl
    push_cast at this
    linarith [r.coe_nonneg]
  have hgrade : ∀ Δ, fisherInformation volume (fun θ x => gaussianPDFReal θ (v + 2 * r) x) Δ =
      1 / (v + 2 * r : ℝ) := by
    intro Δ
    have := fisherInformation_gaussianPDFReal_affine 1 0 hw Δ
    simp only [one_mul, add_zero, one_pow] at this
    rw [this]
    push_cast
    rfl
  have hpi := pi_pos
  have hwpos : (0 : ℝ) < v + 2 * r := by positivity
  refine ⟨hgrade, fun hr Δ => ?_, fun hr => ?_⟩
  · rw [hgrade]
    refine (comparison_information_le hv Δ).1.trans ?_
    rw [div_le_div_iff₀ (by positivity) hwpos]
    nlinarith
  · rw [hgrade, ((comparison_information_le hv 0).2.2 rfl)]
    rw [div_lt_div_iff₀ hwpos (by positivity)]
    nlinarith

end MathlibExt.Probability.Statistics.InformationInAComparison
