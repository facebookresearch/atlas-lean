/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Basic.Real.Sign
import MathlibExt.Probability.Martingale.BipowerVariation
import MathlibExt.Probability.BrownianHolder

/-!
# How large should a test before a choice be

Two versions of a system are offered to $N$ users. A test gives each version to $n$ users, and then
the version that did better in the test is given to the $N - 2n$ other users. How large should the
test be?

The difference $\Delta$ of the mean results per user of the two versions has the prior law
$\mathcal N(0, \sigma^2)$. The test measures $\Delta + Z$, where the noise $Z$ is independent of
$\Delta$ and has the law $\mathcal N(0, 2s^2/n)$, $s$ being the standard deviation of one result.
Gains are counted over giving each version to half of the users. Let $r = 2s^2/\sigma^2$ and
$c = \sigma/\sqrt{2\pi}$.

* `testGain`, `bestTestSize`: the gain $c(N - 2n)\sqrt{n/(n + r)}$ of a test, and the size
  $n^* = \sqrt{(3r/4)^2 + rN/4} - 3r/4$.
* `integral_sign_add_mul_eq`:
  $\mathbb E[\operatorname{sign}(\Delta + Z)\, \Delta] = \sqrt{2/\pi}\, v/\sqrt{v + w}$ for
  independent centred Gaussian variables $\Delta$ and $Z$ of variances $v, w \ge 0$, with $0/0 = 0$.
* `testGain_eq_integral`: for $\sigma \ge 0$ and $n > 0$, the expected gain of the test is
  $c(N - 2n)\sqrt{n/(n + r)}$, and knowing $\Delta$ gives $cN$.
* `bestTestSize_spec`: for $r > 0$ and $N > 0$, $0 < n^* < N/6$ and $n^* < \sqrt{rN}/2$; for
  $c > 0$, $n^*$ is the only maximizer of the gain over all sizes $n \ge 0$; and
  $n^*/\sqrt{rN} \to 1/2$ as $N \to \infty$ for a fixed $r$.
* `testGain_loss`: for $c \ge 0$, $r > 0$ and $N > 0$, the best test loses at most $2c\sqrt{rN}$
  against knowing $\Delta$, while a test on a share $\alpha \in [0, 1]$ of the users loses at least
  $\alpha cN$.
* `bestTestSize_examples`: for $r = 100$, $n^* = 100$ when $N = 1000$, and $4925 < n^* < 4926$ when
  $N = 10^6$.

**Reading.** For $r, c, N > 0$ in the real-valued relaxation, $2n^* < N/3$ and at fixed $r$, $n^*$
grows like $\sqrt N$: the best test takes a small share of the users when they are many. For
$N = 10^6$ and $r = 100$, that is $s^2 = 50 \sigma^2$, fewer than $1\,\%$ of the users are in the
test. A larger $r$, that is more noise or smaller differences, asks for a larger test (not
formalized). Nothing is claimed for unknown $\sigma$ or $s$, for several versions, for a test that
may stop early or for a prior with a nonzero mean.

## References

* E. M. Feit and R. Berman, *Test & Roll: Profit-Maximizing A/B Tests*, Marketing Science 38, 2019
  (not read; unverified).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace Cslib.MachineLearning.Bandit

/-- **Gain of a test.** For real numbers $c$, $r$, $N$ and $n$, the gain of a test with $n$ users
per version among $N$ users is
$$G(n) = c\,(N - 2n) \sqrt{\frac{n}{n + r}},$$
with the convention $t/0 = 0$ and $\sqrt t = 0$ for $t < 0$. For $\sigma \ge 0$, $0 < n \le N/2$ and
independent Gaussian measurement error of variance $2s^2/n$, with $c = \sigma/\sqrt{2\pi}$ and
$r = 2s^2/\sigma^2$, it is the expected gain of the test, over giving each of two versions to half
of the users, when the difference of the versions has the prior law $\mathcal N(0, \sigma^2)$ and
one result has the standard deviation $s$.

Source: introduced here. Background: E. M. Feit and R. Berman, *Test & Roll: Profit-Maximizing A/B
Tests*, Marketing Science 38, 2019 (not read; unverified). -/
noncomputable def testGain (c r N n : ℝ) : ℝ := c * (N - 2 * n) * Real.sqrt (n / (n + r))

/-- **Best size of a test.** For real numbers $r$ and $N$, the size
$$n^* = \sqrt{(3r/4)^2 + rN/4} - \frac{3r}{4},$$
the positive root of $4n^2 + 6rn = rN$ when $r > 0$ and $N > 0$.

Source: introduced here. Background: E. M. Feit and R. Berman, *Test & Roll: Profit-Maximizing A/B
Tests*, Marketing Science 38, 2019 (not read; unverified). -/
noncomputable def bestTestSize (r N : ℝ) : ℝ :=
  Real.sqrt ((3 * r / 4) ^ 2 + r * N / 4) - 3 * r / 4

/-! ### Gaussian facts -/

-- The sign function is measurable.
private theorem measurable_sign : Measurable Real.sign := by
  change Measurable fun r : ℝ ↦ if r < 0 then (-1 : ℝ) else if 0 < r then 1 else 0
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      measurable_const)

-- The sign of a real number times the number is its absolute value.
private theorem sign_mul_self (x : ℝ) : Real.sign x * x = |x| := by
  rcases lt_trichotomy x 0 with h | h | h
  · rw [Real.sign_of_neg h, abs_of_neg h]
    ring
  · simp [h]
  · rw [Real.sign_of_pos h, abs_of_pos h, one_mul]

-- The mean absolute value of a centred Gaussian variable of variance `u`.
private theorem integral_abs_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} {u : ℝ≥0} (hU : HasLaw U (gaussianReal 0 u) P) :
    ∫ ω, |U ω| ∂P = Real.sqrt (2 / Real.pi) * Real.sqrt u := by
  have h := hU.integral_comp (f := fun x : ℝ ↦ |x|) continuous_abs.aestronglyMeasurable
  change ∫ ω, |U ω| ∂P = _ at h
  rw [h]
  have h1 := integral_abs_rpow_gaussianReal u (β := 1) zero_le_one
  simp only [Real.rpow_one] at h1
  rw [h1, MathlibExt.Probability.Martingale.integral_abs_gaussianReal, ← Real.sqrt_eq_rpow,
    mul_comm]

/-! ### The theorems -/

/-- **For independent centred Gaussian variables $\Delta$ and $Z$ with variances $v \ge 0$ and
$w \ge 0$, the mean of $\operatorname{sign}(\Delta + Z)\,\Delta$ is
$\sqrt{2/\pi}\, v/\sqrt{v + w}$.** Let $\Delta$ and $Z$ be independent real random variables on a
measure space, with the laws $\mathcal N(0, v)$ and $\mathcal N(0, w)$, a variance $0$ meaning the
point mass at $0$, and let $\operatorname{sign}$ be the sign function, with
$\operatorname{sign} 0 = 0$. Then
$$\mathbb E[\operatorname{sign}(\Delta + Z)\, \Delta]
  = \sqrt{\frac{2}{\pi}}\, \frac{v}{\sqrt{v + w}},$$
with $0/0 = 0$ when $v = w = 0$.

Source: derived here. Background: E. M. Feit and R. Berman, *Test & Roll: Profit-Maximizing A/B
Tests*, Marketing Science 38, 2019 (not read; unverified). -/
theorem integral_sign_add_mul_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Δ Z : Ω → ℝ}
    {v w : ℝ≥0} (hΔ : HasLaw Δ (gaussianReal 0 v) P) (hZ : HasLaw Z (gaussianReal 0 w) P)
    (hind : IndepFun Δ Z P) :
    ∫ ω, Real.sign (Δ ω + Z ω) * Δ ω ∂P = Real.sqrt (2 / Real.pi) * v / Real.sqrt (v + w) := by
  have hP : IsProbabilityMeasure P := hΔ.hasGaussianLaw.isProbabilityMeasure
  by_cases hv : v = 0
  · -- the difference vanishes almost surely
    have hΔ0 : ∀ᵐ ω ∂P, Δ ω = 0 := by
      have h := hΔ.map_eq
      rw [hv, gaussianReal_zero_var] at h
      have h0 : ∀ᵐ x ∂(P.map Δ), x = 0 := by
        rw [h]
        exact (ae_dirac_iff (measurableSet_singleton 0)).2 rfl
      exact ae_of_ae_map hΔ.aemeasurable h0
    rw [integral_eq_zero_of_ae (hΔ0.mono fun ω h ↦ by simp [h]), hv]
    simp
  · have hv0 : (0 : ℝ) < v := by
      have := v.coe_nonneg
      exact lt_of_le_of_ne this (fun h ↦ hv (NNReal.coe_eq_zero.1 h.symm))
    set u : ℝ≥0 := v + w with hu
    have hu0 : (0 : ℝ) < u := by
      have : (u : ℝ) = v + w := by simp [hu]
      rw [this]
      linarith [w.coe_nonneg]
    -- the measured difference
    have hU : HasLaw (fun ω ↦ Δ ω + Z ω) (gaussianReal 0 u) P := by
      refine ⟨hΔ.aemeasurable.add hZ.aemeasurable, ?_⟩
      have := gaussianReal_add_gaussianReal_of_indepFun hind hΔ hZ
      rw [zero_add] at this
      exact this
    set a : ℝ := v / u with ha
    have hΔ2 := hΔ.hasGaussianLaw.memLp_two
    have hZ2 := hZ.hasGaussianLaw.memLp_two
    have hU2 := hU.hasGaussianLaw.memLp_two
    -- the difference minus its best linear prediction from the measured difference
    set W : Ω → ℝ := fun ω ↦ Δ ω - a * (Δ ω + Z ω) with hW
    have hΔZ := IndepFun.hasGaussianLaw hΔ.hasGaussianLaw hZ.hasGaussianLaw hind
    have hUW : HasGaussianLaw (fun ω ↦ (Δ ω + Z ω, W ω)) P := by
      have := hΔZ.map_fun ((ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (ContinuousLinearMap.fst ℝ ℝ ℝ -
          a • (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)))
      convert this using 2 with ω
      simp [hW]
      ring
    have hvarΔ : cov[Δ, Δ; P] = v := by
      rw [covariance_self hΔ.aemeasurable, hΔ.variance_eq, variance_id_gaussianReal]
    have hvarU : cov[fun ω ↦ Δ ω + Z ω, fun ω ↦ Δ ω + Z ω; P] = u := by
      rw [covariance_self hU.aemeasurable, hU.variance_eq, variance_id_gaussianReal]
    have hZΔ : cov[Z, Δ; P] = 0 := hind.symm.covariance_eq_zero hZ2 hΔ2
    have hcov : cov[fun ω ↦ Δ ω + Z ω, W; P] = 0 := by
      rw [hW, covariance_fun_sub_right hU2 hΔ2 (hU2.const_mul a), covariance_const_mul_right,
        hvarU, show (fun ω ↦ Δ ω + Z ω) = Δ + Z from rfl, covariance_add_left hΔ2 hZ2 hΔ2, hvarΔ,
        hZΔ, ha]
      field_simp
      ring
    have hindUW := hUW.indepFun_of_covariance_eq_zero hcov
    have hWm : AEMeasurable W P := hΔ.aemeasurable.sub (hU.aemeasurable.const_mul a)
    have hEΔ : ∫ ω, Δ ω ∂P = 0 := by rw [hΔ.integral_eq, integral_id_gaussianReal]
    have hEZ : ∫ ω, Z ω ∂P = 0 := by rw [hZ.integral_eq, integral_id_gaussianReal]
    have hΔi := hΔ2.integrable one_le_two
    have hZi := hZ2.integrable one_le_two
    have hEW : ∫ ω, W ω ∂P = 0 := by
      have h1 : ∫ ω, W ω ∂P = ∫ ω, Δ ω ∂P - a * ((∫ ω, Δ ω ∂P) + ∫ ω, Z ω ∂P) := by
        rw [← integral_add hΔi hZi, ← integral_const_mul]
        exact integral_sub hΔi ((hΔi.add hZi).const_mul a)
      rw [h1, hEΔ, hEZ]
      ring
    have hsW : ∫ ω, Real.sign (Δ ω + Z ω) * W ω ∂P = 0 := by
      have h := hindUW.integral_fun_comp_mul_comp (f := Real.sign) (g := id) hU.aemeasurable hWm
        measurable_sign.aestronglyMeasurable aestronglyMeasurable_id
      simp only [id] at h
      rw [h, hEW, mul_zero]
    have hWi : Integrable W P := hΔi.sub ((hΔi.add hZi).const_mul a)
    have hbound : ∀ᵐ ω ∂P, ‖Real.sign (Δ ω + Z ω)‖ ≤ 1 := Eventually.of_forall fun ω ↦ by
      rcases Real.sign_apply_eq (Δ ω + Z ω) with h | h | h <;> simp [h]
    have hsm : AEStronglyMeasurable (fun ω ↦ Real.sign (Δ ω + Z ω)) P :=
      (measurable_sign.comp_aemeasurable hU.aemeasurable).aestronglyMeasurable
    have hi1 : Integrable (fun ω ↦ Real.sign (Δ ω + Z ω) * (Δ ω + Z ω)) P :=
      (hΔi.add hZi).bdd_mul hsm hbound
    have hi2 : Integrable (fun ω ↦ Real.sign (Δ ω + Z ω) * W ω) P := hWi.bdd_mul hsm hbound
    have hsplit : (fun ω ↦ Real.sign (Δ ω + Z ω) * Δ ω) = fun ω ↦
        a * (Real.sign (Δ ω + Z ω) * (Δ ω + Z ω)) + Real.sign (Δ ω + Z ω) * W ω := by
      funext ω
      simp only [hW]
      ring
    rw [hsplit, integral_add (hi1.const_mul a) hi2, integral_const_mul, hsW, add_zero]
    simp only [sign_mul_self]
    rw [integral_abs_of_hasLaw hU, ha]
    have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu0.le
    have hs0 : 0 < Real.sqrt u := Real.sqrt_pos.2 hu0
    have hcast : (v : ℝ) + w = u := by simp [hu]
    rw [hcast]
    field_simp
    exact hsq

/-- **With a difference of prior law $\mathcal N(0, \sigma^2)$, $\sigma \ge 0$, and a measured
difference with independent noise of law $\mathcal N(0, 2s^2/n)$, $n > 0$, the expected gain of a
test of $n$ users per version among $N$ users is $c(N - 2n)\sqrt{n/(n + r)}$, with
$c = \sigma/\sqrt{2\pi}$ and $r = 2s^2/\sigma^2$, and knowing the difference gives $cN$.** Two
versions of a system are offered to $N$ users. A test gives each version to $n$ users; then the
version that did better in the test is given to the $N - 2n$ other users. The difference $\Delta$ of
the mean results per user of the two versions is unknown and has the prior law
$\mathcal N(0, \sigma^2)$; the test measures $X = \Delta + Z$, where the noise $Z$ is independent of
$\Delta$ and has the law $\mathcal N(0, 2s^2/n)$, $s$ being the standard deviation of one result.
The rule gives the first version to the other users when $X > 0$ and the second when $X < 0$;
written with the sign function ($\operatorname{sign} 0 = 0$), its gain over giving each version to
half of the users is $(N - 2n)\, \mathbb E[\operatorname{sign}(X)\, \Delta]/2$. Let $\sigma \ge 0$,
$n > 0$ and let $s$ and $N$ be real. Then:

1. $(N - 2n)\, \mathbb E[\operatorname{sign}(\Delta + Z)\, \Delta]/2 = c (N - 2n) \sqrt{n/(n + r)}$,
   with $c = \sigma/\sqrt{2\pi}$, $r = 2s^2/\sigma^2$ and $t/0 = 0$;
2. giving every user the better version, as if $\Delta$ were known, has the gain
   $N\, \mathbb E[\operatorname{sign}(\Delta)\, \Delta]/2 = cN$.

Source: derived here. Background: E. M. Feit and R. Berman, *Test & Roll: Profit-Maximizing A/B
Tests*, Marketing Science 38, 2019 (not read; unverified). -/
theorem testGain_eq_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Δ Z : Ω → ℝ}
    {σ s N n : ℝ} (hσ : 0 ≤ σ) (hn : 0 < n) (hΔ : HasLaw Δ (gaussianReal 0 (σ ^ 2).toNNReal) P)
    (hZ : HasLaw Z (gaussianReal 0 (2 * s ^ 2 / n).toNNReal) P) (hind : IndepFun Δ Z P) :
    (N - 2 * n) / 2 * ∫ ω, Real.sign (Δ ω + Z ω) * Δ ω ∂P =
      testGain (σ / Real.sqrt (2 * Real.pi)) (2 * s ^ 2 / σ ^ 2) N n ∧
    N / 2 * ∫ ω, Real.sign (Δ ω) * Δ ω ∂P = σ / Real.sqrt (2 * Real.pi) * N := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi : Real.sqrt (2 / Real.pi) * Real.sqrt (2 * Real.pi) = 2 := by
    rw [← Real.sqrt_mul (by positivity), show 2 / Real.pi * (2 * Real.pi) = 2 ^ 2 by field_simp,
      Real.sqrt_sq (by norm_num)]
  have hs2pi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have hσ2 : ((σ ^ 2).toNNReal : ℝ) = σ ^ 2 := Real.coe_toNNReal _ (sq_nonneg σ)
  have hq0 : 0 ≤ 2 * s ^ 2 / n := by positivity
  have hq : ((2 * s ^ 2 / n).toNNReal : ℝ) = 2 * s ^ 2 / n := Real.coe_toNNReal _ hq0
  refine ⟨?_, ?_⟩
  · rw [integral_sign_add_mul_eq hΔ hZ hind, testGain, hσ2, hq]
    rcases hσ.eq_or_lt with h0 | hpos
    · subst h0
      simp
    · have hD : 0 < σ ^ 2 + 2 * s ^ 2 / n := by positivity
      have hratio : n / (n + 2 * s ^ 2 / σ ^ 2) = σ ^ 2 / (σ ^ 2 + 2 * s ^ 2 / n) := by
        field_simp
      rw [hratio, Real.sqrt_div (sq_nonneg σ), Real.sqrt_sq hσ]
      have hsD : 0 < Real.sqrt (σ ^ 2 + 2 * s ^ 2 / n) := Real.sqrt_pos.2 hD
      field_simp
      linear_combination (N - 2 * n) * h2pi
  · simp only [sign_mul_self]
    rw [integral_abs_of_hasLaw hΔ, hσ2, Real.sqrt_sq hσ]
    field_simp
    linear_combination (σ * N) * h2pi

/-- **For $r > 0$ and $N > 0$, the size $n^* = \sqrt{(3r/4)^2 + rN/4} - 3r/4$ lies strictly between
$0$ and $N/6$ and below $\sqrt{rN}/2$, solves $4n^2 + 6rn = rN$, and is the only maximizer of the
gain $c(N - 2n)\sqrt{n/(n + r)}$ over all sizes $n \ge 0$ when $c > 0$; moreover $n^*/\sqrt{rN}$
tends to $1/2$ as $N \to \infty$.** Let $r > 0$ and $N > 0$, and let
$G(n) = c(N - 2n)\sqrt{n/(n + r)}$ be the gain of a test with $n$ users per version. Then:

1. $0 < n^* < N/6$ and $n^* < \sqrt{rN}/2$;
2. $4 n^{*2} + 6 r n^* = rN$;
3. for every $c > 0$ and every $n \ge 0$ with $n \ne n^*$, $G(n) < G(n^*)$;
4. $n^*/\sqrt{rN} \to 1/2$ as $N \to \infty$, for the fixed $r$.

Source: derived here. Background: E. M. Feit and R. Berman, *Test & Roll: Profit-Maximizing A/B
Tests*, Marketing Science 38, 2019 (not read; unverified). -/
theorem bestTestSize_spec {r N : ℝ} (hr : 0 < r) (hN : 0 < N) :
    0 < bestTestSize r N ∧ bestTestSize r N < N / 6 ∧
    bestTestSize r N < Real.sqrt (r * N) / 2 ∧
    4 * bestTestSize r N ^ 2 + 6 * r * bestTestSize r N = r * N ∧
    (∀ c, 0 < c → ∀ n, 0 ≤ n → n ≠ bestTestSize r N →
      testGain c r N n < testGain c r N (bestTestSize r N)) ∧
    Tendsto (fun M ↦ bestTestSize r M / Real.sqrt (r * M)) atTop (𝓝 (1 / 2)) := by
  set m := bestTestSize r N with hm
  have hD : 0 ≤ (3 * r / 4) ^ 2 + r * N / 4 := by positivity
  have hsq := Real.sq_sqrt hD
  have hm0 : 0 < m := by
    rw [hm, bestTestSize, sub_pos]
    exact Real.lt_sqrt_of_sq_lt (by nlinarith)
  have heq : 4 * m ^ 2 + 6 * r * m = r * N := by
    have : m + 3 * r / 4 = Real.sqrt ((3 * r / 4) ^ 2 + r * N / 4) := by
      rw [hm, bestTestSize]
      ring
    nlinarith
  have hmN6 : m < N / 6 := by
    have : 0 < r * (N - 6 * m) := by nlinarith [mul_pos hm0 hm0]
    linarith [(mul_pos_iff_of_pos_left hr).1 this]
  have hmN : m < N / 2 := by linarith
  have hmsq : m < Real.sqrt (r * N) / 2 := by
    have : 2 * m < Real.sqrt (r * N) := Real.lt_sqrt_of_sq_lt (by nlinarith)
    linarith
  refine ⟨hm0, hmN6, hmsq, heq, fun c hc n hn hne ↦ ?_, ?_⟩
  · have hmr : 0 < m + r := by linarith
    have hGm : 0 < testGain c r N m := by
      rw [testGain]
      have : 0 < Real.sqrt (m / (m + r)) := Real.sqrt_pos.2 (div_pos hm0 hmr)
      have : 0 < N - 2 * m := by linarith
      positivity
    rcases lt_or_ge (N / 2) n with hbig | hsmall
    · -- beyond half of the users the gain is not positive
      have : testGain c r N n ≤ 0 := by
        rw [testGain]
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos hc.le (by linarith)) (Real.sqrt_nonneg _)
      linarith
    · have hnr : 0 < n + r := by linarith
      have hGn : 0 ≤ testGain c r N n := by
        rw [testGain]
        have : 0 ≤ N - 2 * n := by linarith
        positivity
      -- compare the squares
      have hkey : (N - 2 * n) ^ 2 * (n / (n + r)) < (N - 2 * m) ^ 2 * (m / (m + r)) := by
        rw [mul_div_assoc', mul_div_assoc', div_lt_div_iff₀ hnr hmr]
        have hid : r * ((N - 2 * m) ^ 2 * m * (n + r) - (N - 2 * n) ^ 2 * n * (m + r)) =
            4 * (m - n) ^ 2 * (4 * m ^ 2 + 4 * m * r - n * r) * (m + r) := by
          linear_combination (-(m - n) * (N * r + 4 * m ^ 2 - 4 * m * n + 2 * m * r - 4 * n * r))
            * heq
        have hpos : 0 < 4 * (m - n) ^ 2 * (4 * m ^ 2 + 4 * m * r - n * r) * (m + r) := by
          have h1 : 0 < (m - n) ^ 2 := by
            have : m - n ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
            positivity
          have h2 : 0 < 4 * m ^ 2 + 4 * m * r - n * r := by nlinarith
          positivity
        nlinarith
      have hsq' : testGain c r N n ^ 2 < testGain c r N m ^ 2 := by
        simp only [testGain, mul_pow, Real.sq_sqrt (div_nonneg hn hnr.le),
          Real.sq_sqrt (div_nonneg hm0.le hmr.le)]
        rw [mul_assoc, mul_assoc]
        exact mul_lt_mul_of_pos_left hkey (by positivity)
      exact lt_of_pow_lt_pow_left₀ 2 hGm.le hsq'
  · -- the limit of `n* / √(rM)`
    have hlim : Tendsto (fun M : ℝ ↦ Real.sqrt (9 * r / 16 * M⁻¹ + 1 / 4) -
        3 / 4 * Real.sqrt (r * M⁻¹)) atTop (𝓝 (1 / 2)) := by
      have h1 : Tendsto (fun M : ℝ ↦ M⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
      have h2 := ((Real.continuous_sqrt.tendsto _).comp
        ((h1.const_mul (9 * r / 16)).add_const (1 / 4)))
      have h3 := (((Real.continuous_sqrt.tendsto _).comp (h1.const_mul r)).const_mul (3 / 4))
      have := h2.sub h3
      simp only [mul_zero, zero_add, Real.sqrt_zero, sub_zero, Function.comp_def] at this
      convert this using 2
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with M hM
    have hrM : 0 < r * M := mul_pos hr hM
    have hsrM : 0 < Real.sqrt (r * M) := Real.sqrt_pos.2 hrM
    rw [bestTestSize, sub_div]
    congr 1
    · rw [← Real.sqrt_div' _ hrM.le]
      congr 1
      field_simp
      ring
    · rw [show r * M⁻¹ = r ^ 2 / (r * M) by field_simp, Real.sqrt_div' _ hrM.le,
        Real.sqrt_sq hr.le]
      ring

/-- **For $c \ge 0$, $r > 0$ and $N > 0$, the best test keeps a gain of at least $cN - 2c\sqrt{rN}$,
while a test on a fixed share $\alpha \in [0, 1]$ of the users keeps at most $(1 - \alpha)cN$.** Let
$c \ge 0$, $r > 0$ and $N > 0$, let $G(n) = c(N - 2n)\sqrt{n/(n + r)}$ be the gain of a test with
$n$ users per version and $n^* = \sqrt{(3r/4)^2 + rN/4} - 3r/4$ the best size. Then:

1. $G(n^*) \ge cN - 2c\sqrt{rN}$;
2. for every $\alpha \in [0, 1]$, $G(\alpha N/2) \le cN - \alpha cN$.

Source: derived here. Background: E. M. Feit and R. Berman, *Test & Roll: Profit-Maximizing A/B
Tests*, Marketing Science 38, 2019 (not read; unverified). -/
theorem testGain_loss {c r N : ℝ} (hc : 0 ≤ c) (hr : 0 < r) (hN : 0 < N) :
    c * N - 2 * c * Real.sqrt (r * N) ≤ testGain c r N (bestTestSize r N) ∧
    ∀ α, 0 ≤ α → α ≤ 1 → testGain c r N (α * N / 2) ≤ c * N - α * c * N := by
  obtain ⟨hm0, hmN, -, -, hmax, -⟩ := bestTestSize_spec hr hN
  set m := bestTestSize r N with hm
  have hGm : 0 ≤ testGain c r N m := by
    rw [testGain]
    have : 0 ≤ N - 2 * m := by linarith
    positivity
  refine ⟨?_, fun α hα hα1 ↦ ?_⟩
  · rcases le_or_gt r N with hrN | hrN
    · set t := Real.sqrt (r * N) with ht
      have ht0 : 0 < t := Real.sqrt_pos.2 (mul_pos hr hN)
      have ht2 : t ^ 2 = r * N := Real.sq_sqrt (mul_pos hr hN).le
      have htN : t ≤ N := by
        rw [ht]
        exact Real.sqrt_le_iff.2 ⟨hN.le, by nlinarith⟩
      have hrt : r ≤ t := by
        rw [ht]
        exact Real.le_sqrt_of_sq_le (by nlinarith)
      -- the test with `√(rN)/2` users per version
      have hn0 : testGain c r N (t / 2) ≤ testGain c r N m := by
        rcases hc.eq_or_lt with h0 | hcpos
        · simp [testGain, ← h0]
        · rcases eq_or_ne (t / 2) m with h | h
          · rw [h]
          · exact (hmax c hcpos (t / 2) (by positivity) h).le
      have hlow : 1 - r / t ≤ Real.sqrt (t / 2 / (t / 2 + r)) := by
        rcases le_or_gt (1 - r / t) 0 with h | h
        · exact h.trans (Real.sqrt_nonneg _)
        · refine Real.le_sqrt_of_sq_le ?_
          rw [show t / 2 / (t / 2 + r) = t / (t + 2 * r) by field_simp]
          rw [show 1 - r / t = (t - r) / t by field_simp, div_pow,
            div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [sq_nonneg r]
      have hgain : c * N - 2 * c * t ≤ testGain c r N (t / 2) := by
        rw [testGain]
        have h1 : 0 ≤ N - 2 * (t / 2) := by linarith
        have h2 : (N - t) * (1 - r / t) = N - 2 * t + r := by
          field_simp
          nlinarith
        calc c * N - 2 * c * t ≤ c * ((N - 2 * (t / 2)) * (1 - r / t)) := by
              rw [show N - 2 * (t / 2) = N - t by ring, h2]
              nlinarith
          _ ≤ c * ((N - 2 * (t / 2)) * Real.sqrt (t / 2 / (t / 2 + r))) := by
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlow h1) hc
          _ = c * (N - 2 * (t / 2)) * Real.sqrt (t / 2 / (t / 2 + r)) := by ring
      linarith
    · have : N < Real.sqrt (r * N) := Real.lt_sqrt_of_sq_lt (by nlinarith)
      nlinarith
  · rw [testGain]
    have hx : 0 ≤ α * N / 2 := by positivity
    have h1 : Real.sqrt (α * N / 2 / (α * N / 2 + r)) ≤ 1 :=
      Real.sqrt_le_one.mpr (div_le_one_of_le₀ (by linarith) (by linarith))
    have h2 : 0 ≤ c * (N - 2 * (α * N / 2)) := mul_nonneg hc (by nlinarith)
    calc c * (N - 2 * (α * N / 2)) * Real.sqrt (α * N / 2 / (α * N / 2 + r))
        ≤ c * (N - 2 * (α * N / 2)) * 1 := mul_le_mul_of_nonneg_left h1 h2
      _ = c * N - α * c * N := by ring

/-- **For $r = 100$, the best size of a test is $100$ for $N = 1000$ users and lies between $4925$
and $4926$ for $N = 10^6$ users.** With $n^*(r, N) = \sqrt{(3r/4)^2 + rN/4} - 3r/4$:

1. $n^*(100, 1000) = 100$;
2. $4925 < n^*(100, 10^6) < 4926$.

Source: derived here. Background: E. M. Feit and R. Berman, *Test & Roll: Profit-Maximizing A/B
Tests*, Marketing Science 38, 2019 (not read; unverified). -/
theorem bestTestSize_examples :
    bestTestSize 100 1000 = 100 ∧ 4925 < bestTestSize 100 (10 ^ 6) ∧
      bestTestSize 100 (10 ^ 6) < 4926 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [bestTestSize, show (3 * 100 / 4 : ℝ) ^ 2 + 100 * 1000 / 4 = 175 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  · rw [bestTestSize, lt_sub_iff_add_lt]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  · rw [bestTestSize, sub_lt_iff_lt_add]
    exact (Real.sqrt_lt' (by norm_num)).2 (by norm_num)

end Cslib.MachineLearning.Bandit
