/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import MathlibExt.Analysis.LaplaceTransform.NewmanTauberian
import MathlibExt.Analysis.ScalarCalculus
import MathlibExt.NumberTheory.LSeries.InvRiemannZetaGrowth
import MathlibExt.NumberTheory.LSeries.PrimeLog
import MathlibExt.NumberTheory.PrimeCounting.NormalizedThetaError
import MathlibExt.NumberTheory.ZetaClassicalZeroFreeRegion

/-!
# Logarithmic expansions of the prime counting function

The leading equivalent in the prime number theorem does not suffice: we need three terms.
We apply Newman's estimate on a rectangle of half-height `u ^ 12` extending `1 / u` to the left
of the imaginary axis. The classical zero-free region contains this left strip after translation
by one. Landau's lemma applied to `(s - 1) ζ(s)` gives a polynomial bound for the logarithmic
derivative there, including near the pole of `ζ`. For times at least `u ^ 2`, the primitive of
the normalized theta error is then within `O(1 / u ^ 12)` of its limit. Monotonicity of theta
recovers a pointwise bound by averaging on intervals of length `1 / u ^ 6`. Abel summation and
Taylor expansions of the logarithm and reciprocal finish the proof.

## References

* [Paul Kinlaw, Megan Triplett, and William Tripp, *Almost Primes of Almost Prime Index*
  (Lemma 5, pp. 4–5)][kinlaw2024almost].
-/

namespace MetaMathlibExt

open Filter Asymptotics Topology MeasureTheory Real Chebyshev Nat.Primes
open MathlibExt.NumberTheory.ZetaClassicalZeroFreeRegionWanted

section Strip

-- On the centre line of the Landau discs, control the reciprocal by a power of the height.
private lemma zeta₁_reciprocal_on_line :
    ∃ C : ℝ, 0 < C ∧ ∃ n : ℕ, ∀ R : ℝ, 1 ≤ R → ∀ w : ℂ, w.re = 1 → |w.im| ≤ R →
      ‖(riemannZeta₁ w)⁻¹‖ ≤ C * R ^ n := by
  obtain ⟨B, A, hB, hA, hhigh⟩ := exists_norm_inv_riemannZeta_le_rpow 1
  let p (y : ℝ) := (1 : ℂ) + y * Complex.I
  have hc : Continuous (fun y => (riemannZeta₁ (p y))⁻¹) := by
    refine (differentiable_riemannZeta₁.continuous.comp (show Continuous p by
      unfold p; fun_prop)).inv₀ ?_
    intro y
    exact riemannZeta₁_ne_zero_of_one_le_re (by simp [p])
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuousOn (s := Set.Icc (-2) 2))
  refine ⟨B + |D| + 1, by positivity, ⌈A⌉₊, fun R hR w hw hi => ?_⟩
  rcases le_total |w.im| 2 with hlo | hlo
  · have hb := hD w.im (abs_le.mp hlo)
    rw [show p w.im = w by apply Complex.ext <;> simp [p, hw]] at hb
    exact hb.trans ((show D ≤ B + |D| + 1 by linarith [le_abs_self D]).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hR)))
  have hne : w ≠ 1 := fun h => by norm_num [h] at hlo
  have hl : 1 ≤ ‖w - 1‖ := by
    have h := Complex.abs_im_le_norm (w - 1)
    simp only [Complex.sub_im, Complex.one_im, sub_zero] at h
    linarith
  have h := hhigh w hw.ge hw.le hlo
  rw [riemannZeta_eq_inv_sub_mul hne, mul_inv, inv_inv, norm_mul] at h
  refine (le_mul_of_one_le_left (norm_nonneg _) hl).trans (h.trans ?_)
  have hp : |w.im| ^ A ≤ R ^ ⌈A⌉₊ := by
    calc _ ≤ R ^ A := Real.rpow_le_rpow (abs_nonneg _) hi hA
      _ ≤ R ^ (⌈A⌉₊ : ℝ) := Real.rpow_le_rpow_of_exponent_le hR (Nat.le_ceil _)
      _ = _ := Real.rpow_natCast _ _
  exact mul_le_mul (by linarith [abs_nonneg D]) hp (by positivity) (by positivity)

private lemma zeta₁_upper {R : ℝ} (hR : 1 ≤ R) {z : ℂ} (hre : 1 / 2 ≤ z.re)
    (hz : ‖z‖ ≤ 4 * R) : ‖riemannZeta₁ z‖ ≤ 50 * R ^ 2 := by
  rcases eq_or_ne z 1 with rfl | hne
  · rw [riemannZeta₁_one, norm_one]; nlinarith
  have hd : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hb : ‖z - 1‖ ≤ 5 * R := by linarith [norm_sub_le z 1, norm_one (α := ℂ)]
  have ht : ‖z‖ / z.re ≤ 8 * R := (div_le_iff₀ (by linarith : 0 < z.re)).mpr (by nlinarith)
  have h := norm_riemannZeta_le_of_re_pos (by linarith : 0 < z.re) hne
  rw [riemannZeta_eq_inv_sub_mul hne, norm_mul, norm_inv, inv_mul_eq_div] at h
  calc _ ≤ (1 / ‖z - 1‖ + 1 + ‖z‖ / z.re) * ‖z - 1‖ := (div_le_iff₀ hd).mp h
    _ = 1 + (1 + ‖z‖ / z.re) * ‖z - 1‖ := by field_simp; ring
    _ ≤ 1 + (1 + 8 * R) * (5 * R) := by gcongr
    _ ≤ _ := by nlinarith

-- At height u^12 the entire strip of width 2/u lies within the classical zero-free region.
private lemma zeta₁_strip : ∀ᶠ u : ℝ in atTop, ∀ z : ℂ, 1 - 2 / u ≤ z.re →
    |z.im| ≤ u ^ 12 + 1 → riemannZeta₁ z ≠ 0 := by
  obtain ⟨c, hc, hfree⟩ := riemannZeta_ne_zero_of_classical_zero_free_region
  filter_upwards [eventually_ge_atTop (4 : ℝ),
    Real.isLittleO_log_id_atTop.bound (show 0 < c / 52 by positivity)] with u hu hlog
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  simp only [id, Real.norm_eq_abs, abs_of_pos hu0, abs_of_nonneg (log_nonneg hu1)] at hlog
  intro z hre him
  rcases eq_or_ne z 1 with rfl | hne
  · simp
  have hL : 0 < log (2 + |z.im|) := log_pos (by linarith [abs_nonneg z.im])
  have hpow : 2 + |z.im| ≤ u ^ 13 := by
    rw [show (13 : ℕ) = 12 + 1 from rfl, pow_succ]
    nlinarith [one_le_pow₀ (n := 12) hu1]
  have hsmall := log_le_log (by positivity) hpow
  rw [Real.log_pow] at hsmall
  norm_num at hsmall
  have hlt : 2 / u < c / log (2 + |z.im|) := by
    rw [div_lt_div_iff₀ hu0 hL]
    linarith [mul_pos hc hu0]
  have hn := hfree z hne (by linarith)
  rw [riemannZeta_eq_inv_sub_mul hne] at hn
  exact (mul_ne_zero_iff.mp hn).2

private lemma zeta₁_logDeriv_strip : ∀ᶠ u : ℝ in atTop, ∀ s : ℂ,
    -1 / u ≤ s.re → s.re ≤ 0 → |s.im| ≤ u ^ 12 →
    ‖deriv riemannZeta₁ (s + 1) / riemannZeta₁ (s + 1)‖ ≤ 12 * u ^ 2 := by
  obtain ⟨C, hC, n, hrec⟩ := zeta₁_reciprocal_on_line
  filter_upwards [eventually_ge_atTop (12 : ℝ), zeta₁_strip,
    (tendsto_exp_div_pow_atTop (12 * (2 + n))).eventually (eventually_ge_atTop (50 * C))]
    with u hu hfree hexp
  intro s hlo hhi him
  have hu0 : 0 < u := by linarith
  have hR : 1 ≤ u ^ 12 := one_le_pow₀ (by linarith)
  let w := s + 1 - (s.re : ℂ)
  have hw : w.re = 1 := by simp [w]
  have hi : |w.im| ≤ u ^ 12 := by simpa [w] using him
  have hball (z : ℂ) (hz : ‖z - w‖ ≤ 6 / u) : 1 / 2 ≤ z.re ∧ ‖z‖ ≤ 4 * u ^ 12 := by
    have h := (Complex.abs_re_le_norm (z - w)).trans hz
    rw [Complex.sub_re, hw, abs_le] at h
    have hw' := Complex.norm_le_abs_re_add_abs_im w
    rw [hw, abs_one] at hw'
    have : 6 / u ≤ 1 / 2 := (div_le_iff₀ hu0).mpr (by linarith)
    constructor
    · linarith
    · linarith [norm_sub_norm_le z w]
  have hbound (z : ℂ) (hz : z ∈ Metric.sphere w (6 / u)) :
      ‖riemannZeta₁ z‖ ≤ exp u * ‖riemannZeta₁ w‖ := by
    rw [Metric.mem_sphere, dist_eq_norm] at hz
    obtain ⟨hz₁, hz₂⟩ := hball z hz.le
    have hn := norm_pos_iff.mpr (riemannZeta₁_ne_zero_of_one_le_re hw.ge)
    rw [← div_le_iff₀ hn, div_eq_mul_inv, ← norm_inv]
    calc _ ≤ (50 * (u ^ 12) ^ 2) * (C * (u ^ 12) ^ n) :=
              mul_le_mul (zeta₁_upper hR hz₁ hz₂) (hrec _ hR w hw hi) (norm_nonneg _)
                (by positivity)
      _ = 50 * C * u ^ (12 * (2 + n)) := by rw [pow_mul, pow_add]; ring
      _ ≤ _ := (le_div_iff₀ (by positivity : 0 < u ^ (12 * (2 + n)))).mp hexp
  have hn (z : ℂ) (hz : z ∈ Metric.closedBall w (6 / u / 3)) : riemannZeta₁ z ≠ 0 := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have ha := (Complex.abs_re_le_norm (z - w)).trans hz
    rw [Complex.sub_re, hw, abs_le] at ha
    have hb := (Complex.abs_im_le_norm (z - w)).trans hz
    rw [Complex.sub_im] at hb
    apply hfree
    · rw [show (6 : ℝ) / u / 3 = 2 / u by ring] at ha
      linarith
    · linarith [abs_sub_abs_le_abs_sub z.im w.im, (div_le_iff₀ hu0).mpr
        (show 6 ≤ 1 * u by linarith)]
  have hs : s + 1 ∈ Metric.closedBall w (6 / u / 6) := by
    rw [Metric.mem_closedBall, dist_eq_norm, show s + 1 - w = (s.re : ℂ) by unfold w; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hhi]
    rw [show (6 : ℝ) / u / 6 = -(-1 / u) by ring]
    exact neg_le_neg hlo
  exact (norm_deriv_div_le (by positivity) hu0 differentiable_riemannZeta₁.differentiableOn
    hn hbound hs).trans (le_of_eq (by field_simp; ring))

private lemma theta_continuation_strip : ∀ᶠ u : ℝ in atTop, ∀ s : ℂ, -1 / u ≤ s.re →
    |s.im| ≤ u ^ 12 → AnalyticAt ℂ normalizedThetaErrorContinuation s ∧
      (s.re ≤ 0 → ‖normalizedThetaErrorContinuation s‖ ≤ 30 * u ^ 2) := by
  obtain ⟨K, hK⟩ := summable_correctionMajorant (σ₀ := 3 / 4) (by norm_num)
  filter_upwards [eventually_ge_atTop (4 : ℝ), eventually_ge_atTop K, zeta₁_strip,
    zeta₁_logDeriv_strip] with u hu huK hfree hderiv
  intro s hlo him
  have hu0 : 0 < u := by linarith
  have hre : 3 / 4 ≤ (s + 1).re := by
    simp only [Complex.add_re, Complex.one_re]
    linarith [(le_div_iff₀ hu0).mpr (show -1 / 4 * u ≤ -1 by linarith)]
  have hne : riemannZeta₁ (s + 1) ≠ 0 := hfree _
    (by
      rw [Complex.add_re, Complex.one_re, show (2 : ℝ) / u = -2 * (-1 / u) by ring]
      linarith [div_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0) hu0])
    (by simp; linarith)
  have hs : 1 / 2 ≤ ‖s + 1‖ := by
    linarith [Complex.re_le_norm (s + 1)]
  constructor
  · have ha : AnalyticAt ℂ riemannZeta₁ (s + 1) := differentiable_riemannZeta₁.analyticAt _
    have hc := logDirichletCorrection_analyticOn (s + 1) (show 1 / 2 < (s + 1).re by linarith)
    have hshift : AnalyticAt ℂ (fun z : ℂ => z + 1) s := analyticAt_id.add analyticAt_const
    have hg : AnalyticAt ℂ logDirichletContinuation (s + 1) :=
      (ha.deriv.div ha hne).neg.sub hc
    exact ((hg.comp_of_eq hshift rfl).sub analyticAt_const).div hshift
      (norm_pos_iff.mp (show 0 < ‖s + 1‖ by linarith))
  · intro hhi
    have hc : ‖logDirichletCorrection (s + 1)‖ ≤ K :=
      tsum_of_norm_bounded hK (fun x => norm_correctionTerm_le x.1 x.2 _ _ hre)
    unfold normalizedThetaErrorContinuation shiftedLogDirichletContinuation logDirichletContinuation
    rw [norm_div, div_le_iff₀ (by linarith : 0 < ‖s + 1‖)]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    refine (add_le_add (norm_sub_le _ _) le_rfl).trans ?_
    rw [norm_neg]
    nlinarith [hderiv s hlo hhi him, mul_le_mul_of_nonneg_left hs (sq_nonneg u)]

end Strip

-- A single choice of the rectangle works uniformly for every T ≥ u².
private lemma theta_primitive_bound : ∀ᶠ u : ℝ in atTop, ∀ T : ℝ, u ^ 2 ≤ T →
    |(normalizedThetaErrorContinuation 0).re - ∫ t in (0 : ℝ)..T, normalizedThetaError t| ≤
      500 / u ^ 12 := by
  filter_upwards [theta_continuation_strip, eventually_ge_atTop (2 : ℝ),
    (tendsto_exp_div_pow_atTop 27).eventually (eventually_ge_atTop 1)] with u hg hu he
  intro T hT
  have hu0 : 0 < u := by linarith
  have hu1 := one_le_pow₀ (n := 12) (show 1 ≤ u by linarith)
  have hδ : 1 / u < u ^ 12 := lt_of_lt_of_le ((div_lt_iff₀ hu0).mpr (by linarith)) hu1
  have hf (t : ℝ) : ‖(normalizedThetaError t : ℂ)‖ ≤ 4 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    linarith [abs_normalizedThetaError_le t]
  have hm := (Complex.measurable_ofReal.comp measurable_normalizedThetaError)
  have h := newman_tauberian_bound_of_norm_le (fun t => (normalizedThetaError t : ℂ)) 4
    hm.aestronglyMeasurable (by norm_num) (fun t _ => hf t) _ hasLaplace_normalizedThetaError
    (u ^ 12) (1 / u) (30 * u ^ 2) T (by positivity) hδ (by positivity)
    ((sq_nonneg _).trans hT) (fun s hs _ hi => (hg s (by rwa [neg_div]) hi).1)
    (fun s hs hs' hi => (hg s (by rwa [neg_div]) hi).2 hs')
  rw [intervalIntegral.integral_ofReal] at h
  have hsmall : exp (-(1 / u) * T) ≤ 1 / u ^ 27 := by
    have hu27 := (le_div_iff₀ (show 0 < u ^ 27 by positivity)).mp he
    calc _ ≤ exp (-u) := by
            apply exp_le_exp.mpr
            rw [neg_mul, neg_le_neg_iff, one_div, inv_mul_eq_div, le_div_iff₀ hu0]
            nlinarith
      _ ≤ _ := by rw [exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by positivity)
                    (by simpa using hu27)
  have hhigh : 1 / (u ^ 12) ^ 2 ≤ 1 / u ^ 12 :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  refine (le_mul_of_one_le_left (abs_nonneg _) hpi).trans ?_
  refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm
    (normalizedThetaErrorContinuation 0 - ((∫ t in (0 : ℝ)..T, normalizedThetaError t : ℝ) : ℂ)))
    (by positivity : 0 ≤ 2 * Real.pi)).trans (h.trans ?_)
  calc _ ≤ 20 * 4 / u ^ 12 + 4 * (30 * u ^ 2) * (1 / u) ^ 2 / (u ^ 12) ^ 2 +
            10 * u ^ 12 * (30 * u ^ 2) / (1 / u) * (1 / u ^ 27) := by gcongr
    _ = 380 / u ^ 12 + 120 * (1 / (u ^ 12) ^ 2) := by field_simp; ring
    _ ≤ _ := by
      rw [show 500 / u ^ 12 = 380 / u ^ 12 + 120 * (1 / u ^ 12) by ring]
      gcongr

-- Monotonicity of θ gives a one-sided Lipschitz bound even across jumps.
private lemma theta_error_drop {a b : ℝ} (hab : a ≤ b) :
    normalizedThetaError a - 4 * (b - a) ≤ normalizedThetaError b := by
  have ha : theta (exp a) * exp (-a) ≤ 4 := by
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    exact (theta_le_log4_mul_x (exp_pos a).le).trans (mul_le_mul_of_nonneg_right
      (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]) (exp_pos _).le)
  have h₀ := mul_nonneg (theta_nonneg (exp a)) (exp_pos (-a)).le
  unfold normalizedThetaError
  calc _ ≤ theta (exp a) * exp (-a) * (a - b + 1) - 1 := by
            nlinarith [mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hab)]
    _ ≤ theta (exp a) * exp (-a) * exp (a - b) - 1 := by
          gcongr; exact add_one_le_exp _
    _ = theta (exp a) * exp (-b) - 1 := by rw [mul_assoc, ← exp_add]; ring_nf
    _ ≤ _ := by gcongr

private lemma normalizedThetaError_bound : ∀ᶠ u : ℝ in atTop, ∀ T : ℝ, 2 * u ^ 2 ≤ T →
    |normalizedThetaError T| ≤ 1004 / u ^ 6 := by
  filter_upwards [theta_primitive_bound, eventually_ge_atTop (1 : ℝ)] with u h hu
  intro T hT
  have hu0 : 0 < u := by linarith
  let d := 1 / u ^ 6
  have hd : 0 < d := by unfold d; positivity
  have hd₁ : d ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hu) (by positivity)
  have hint (a b : ℝ) : IntervalIntegrable normalizedThetaError volume a b := by
    refine (intervalIntegrable_const (c := log 4 + 1)).mono_fun'
      measurable_normalizedThetaError.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    simpa only [Real.norm_eq_abs] using abs_normalizedThetaError_le x
  have havg (a b : ℝ) (ha : u ^ 2 ≤ a) (hb : u ^ 2 ≤ b) :
      |∫ t in a..b, normalizedThetaError t| ≤ 1000 * d ^ 2 := by
    have ha' := abs_le.mp (h a ha)
    have hb' := abs_le.mp (h b hb)
    have hsum := intervalIntegral.integral_add_adjacent_intervals (hint 0 a) (hint a b)
    rw [show 1000 * d ^ 2 = 2 * (500 / u ^ 12) by unfold d; ring, abs_le]
    constructor <;> linarith
  have hplus := intervalIntegral.integral_mono_on (by linarith : T ≤ T + d)
    (intervalIntegrable_const (c := normalizedThetaError T - 4 * d)) (hint T (T + d))
    (fun t ht => by linarith [theta_error_drop ht.1, ht.2])
  have hminus := intervalIntegral.integral_mono_on (by linarith : T - d ≤ T)
    (hint (T - d) T) (intervalIntegrable_const (c := normalizedThetaError T + 4 * d))
    (fun t ht => by linarith [theta_error_drop ht.2, ht.1])
  rw [intervalIntegral.integral_const, smul_eq_mul] at hplus hminus
  have hu2 := one_le_pow₀ (n := 2) hu
  have ha := abs_le.mp (havg T (T + d) (by linarith) (by linarith))
  have hb := abs_le.mp (havg (T - d) T (by nlinarith) (by linarith))
  rw [show 1004 / u ^ 6 = 1004 * d by unfold d; ring, abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ hd <;> nlinarith

private lemma theta_log_bound : ∀ᶠ x : ℝ in atTop,
    |theta x - x| ≤ 8032 * x / log x ^ 3 := by
  have ht : Tendsto (fun x => √(log x / 2)) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_log_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  filter_upwards [ht.eventually normalizedThetaError_bound, eventually_gt_atTop (1 : ℝ)]
    with x h hx
  have hx₀ : 0 < x := by linarith
  have hl := log_pos hx
  have hsq := Real.sq_sqrt (show 0 ≤ log x / 2 by positivity)
  have hb := h (log x) (by linarith)
  rw [normalizedThetaError, exp_neg, exp_log hx₀, show (6 : ℕ) = 2 * 3 by decide, pow_mul,
    hsq] at hb
  calc _ = |theta x * x⁻¹ - 1| * x := by
            conv_rhs => arg 2; rw [← abs_of_pos hx₀]
            rw [← abs_mul]; congr 1; field_simp
    _ ≤ 1004 / (log x / 2) ^ 3 * x := mul_le_mul_of_nonneg_right hb hx₀.le
    _ = _ := by ring

-- Estimate the integral in Abel summation by comparing its integrand with derivatives.
private lemma theta_abel_integrand {t : ℝ} (ht : 0 < t) (hl : 1000 ≤ log t)
    (hθ : |theta t - t| ≤ 8032 * t / log t ^ 3) :
    ‖theta t / (t * log t ^ 2) - (1 / log t ^ 2 - 6 / log t ^ 4)‖ ≤
      16 / log t ^ 4 - 64 / log t ^ 5 := by
  have hl' : 0 < log t := by linarith
  rw [Real.norm_eq_abs]
  calc _ = |(theta t - t) / (t * log t ^ 2) + 6 / log t ^ 4| := by
            congr 1; field_simp; ring
    _ ≤ |theta t - t| / (t * log t ^ 2) + 6 / log t ^ 4 := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_div, abs_of_pos (by positivity : 0 < t * log t ^ 2),
            abs_of_pos (by positivity : 0 < 6 / log t ^ 4)]
    _ ≤ 8032 * t / log t ^ 3 / (t * log t ^ 2) + 6 / log t ^ 4 := by gcongr
    _ ≤ _ := by field_simp; linarith

private lemma theta_abel_integral :
    (fun x : ℝ => (∫ t in (2 : ℝ)..x, theta t / (t * log t ^ 2)) -
      (x / log x ^ 2 + 2 * (x / log x ^ 3))) =O[atTop] fun x => x / log x ^ 4 := by
  let A (t : ℝ) := theta t / (t * log t ^ 2)
  let F (t : ℝ) := t / log t ^ 2 + 2 * (t / log t ^ 3)
  let f (t : ℝ) := 1 / log t ^ 2 - 6 / log t ^ 4
  let G (t : ℝ) := 16 * (t / log t ^ 4)
  let g (t : ℝ) := 16 / log t ^ 4 - 64 / log t ^ 5
  obtain ⟨a, ha⟩ := eventually_atTop.1 (theta_log_bound.and
    ((tendsto_log_atTop.eventually (eventually_ge_atTop 1000)).and (eventually_ge_atTop 2)))
  have ha₂ := (ha a le_rfl).2.2
  let C := (∫ t in (2 : ℝ)..a, A t) - F a
  apply IsBigO.of_bound (16 + |C|)
  filter_upwards [eventually_ge_atTop a,
    (Real.isLittleO_pow_log_id_atTop (n := 4)).bound one_pos] with x hx hlog
  have hpos (t : ℝ) (ht : t ∈ Set.uIcc a x) : 0 < t ∧ 0 < log t := by
    rw [Set.uIcc_of_le hx] at ht
    have h := (ha t ht.1).2
    constructor <;> linarith
  have hf : IntervalIntegrable f volume a x := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    obtain ⟨ht₀, hl⟩ := hpos t ht
    unfold f; fun_prop (disch := positivity)
  have hg : IntervalIntegrable g volume a x := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    obtain ⟨ht₀, hl⟩ := hpos t ht
    unfold g; fun_prop (disch := positivity)
  have hF (t : ℝ) (ht : t ∈ Set.uIcc a x) : HasDerivAt F (f t) t := by
    obtain ⟨ht₀, hl⟩ := hpos t ht
    have h := Real.hasDerivAt_log ht₀.ne'
    convert (((hasDerivAt_id' t).div (h.pow 2) (pow_ne_zero 2 hl.ne')).fun_add
      (((hasDerivAt_id' t).div (h.pow 3) (pow_ne_zero 3 hl.ne')).const_mul 2)) using 1
    dsimp [f]; field_simp; ring
  have hG (t : ℝ) (ht : t ∈ Set.uIcc a x) : HasDerivAt G (g t) t := by
    obtain ⟨ht₀, hl⟩ := hpos t ht
    have h := Real.hasDerivAt_log ht₀.ne'
    convert (((hasDerivAt_id' t).div (h.pow 4) (pow_ne_zero 4 hl.ne')).const_mul 16) using 1
    dsimp [g]; field_simp; ring
  have hi (b : ℝ) (hab : 2 ≤ b) : IntervalIntegrable A volume 2 b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (integrableOn_theta_div_id_mul_log_sq b)
  have hi' : IntervalIntegrable A volume a x := (hi a ha₂).symm.trans (hi x (ha₂.trans hx))
  have h := intervalIntegral.norm_integral_le_of_norm_le (f := fun t => A t - f t) hx
    (ae_of_all _ fun t ht => theta_abel_integrand (by linarith [ht.1])
      (ha t ht.1.le).2.1 (ha t ht.1.le).1) hg
  rw [intervalIntegral.integral_sub hi' hf, intervalIntegral.integral_eq_sub_of_hasDerivAt hF hf,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hG hg, Real.norm_eq_abs] at h
  have hx₀ : 0 < x := by linarith
  have hlx : 0 < log x := log_pos (by linarith)
  have hge : 1 ≤ x / log x ^ 4 := by
    simp only [id, Real.norm_eq_abs, abs_of_pos hx₀, abs_of_pos (pow_pos hlx 4), one_mul] at hlog
    exact (one_le_div (by positivity)).mpr hlog
  have hGa : 0 ≤ G a := by
    have : 0 < a := by linarith
    unfold G
    positivity
  change ‖(∫ t in (2 : ℝ)..x, A t) - F x‖ ≤ _
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ x / log x ^ 4),
    ← intervalIntegral.integral_add_adjacent_intervals (hi a ha₂) hi']
  calc _ = |(∫ t in a..x, A t) - (F x - F a) + C| := by unfold C; congr 1; ring
    _ ≤ _ := by
      refine (abs_add_le _ _).trans
        ((add_le_add h (le_mul_of_one_le_right (abs_nonneg C) hge)).trans ?_)
      rw [add_mul]
      exact add_le_add (sub_le_self _ hGa) le_rfl

private lemma primeCounting_scaled :
    (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / log x) - 1 -
      (1 / log x + 2 * (1 / log x) ^ 2)) =O[atTop] fun x => (1 / log x) ^ 3 := by
  have hmain : (fun x => (theta x - x) / log x) =O[atTop] fun x => x / log x ^ 4 := by
    apply IsBigO.of_bound 8032
    filter_upwards [theta_log_bound, eventually_gt_atTop (1 : ℝ)] with x h hx
    have hx₀ := zero_lt_one.trans hx
    have hl := log_pos hx
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hl, Real.norm_of_nonneg (by positivity)]
    exact (div_le_div_of_nonneg_right h hl.le).trans (le_of_eq (by ring))
  refine ((hmain.add theta_abel_integral).mul
    (isBigO_refl (fun x : ℝ => log x / x) atTop)).congr' ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hx₀ : 0 < x := by linarith
    have hl := log_pos (show 1 < x by linarith)
    rw [primeCounting_eq_theta_div_log_add_integral hx]
    field_simp
    ring
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx₀ := zero_lt_one.trans hx
    have hl := log_pos hx
    field_simp

-- Substitute a linear and a quadratic term into the logarithm, keeping a cubic remainder.
private lemma log_ratio_expansion {p q a b r : ℝ → ℝ} (hq : ∀ᶠ x in atTop, q x ≠ 0)
    (hr : Tendsto r atTop (𝓝 0)) (ha : a =O[atTop] r)
    (hb : b =O[atTop] fun x => r x ^ 2)
    (h : (fun x => p x / q x - 1 - (a x + b x)) =O[atTop] fun x => r x ^ 3) :
    (fun x => log (p x) - (log (q x) + a x + b x - a x ^ 2 / 2)) =O[atTop]
      fun x => r x ^ 3 := by
  let z (x : ℝ) := p x / q x - 1
  have hr₀ := hr.isBigO_one ℝ
  have hr₁ := isBigO_refl r atTop
  have hr₂ : (fun x => r x ^ 2) =O[atTop] r := by simpa [sq] using hr₁.mul hr₀
  have hr₃ : (fun x => r x ^ 3) =O[atTop] fun x => r x ^ 2 := by
    simpa [pow_succ] using (hr₁.pow 2).mul hr₀
  have hz₂ : (fun x => z x - a x) =O[atTop] fun x => r x ^ 2 :=
    ((h.trans hr₃).add hb).congr_left (fun x => by unfold z; ring)
  have hz : z =O[atTop] r :=
    ((hz₂.trans hr₂).add ha).congr_left (fun x => by ring)
  have ht := hz.trans_tendsto hr
  have hsmall : ∀ᶠ x in atTop, |z x| ≤ 1 / 2 := ht.abs.eventually_le_const (by norm_num)
  have htaylor : (fun x => log (1 + z x) - (z x - z x ^ 2 / 2)) =O[atTop]
      fun x => r x ^ 3 := by
    refine (IsBigO.of_bound' ?_).trans (hz.pow 3)
    filter_upwards [hsmall] with x hx
    simpa only [Real.norm_eq_abs, abs_pow] using ScalarCalculus.abs_log_one_add_sub_quadratic_le hx
  have hdiff := (hz₂.mul (hz.add ha)).const_mul_left (1 / 2 : ℝ)
  refine ((htaylor.add h).sub (hdiff.congr_right (g₂ := fun x => r x ^ 3)
    (fun x => by ring))).congr' ?_ .rfl
  filter_upwards [hq, hsmall] with x hx hs
  have hpos : 0 < 1 + z x := by linarith [(abs_le.mp hs).1]
  have he : p x = q x * (1 + z x) := by unfold z; field_simp; ring
  rw [show log (p x) = log (q x) + log (1 + z x) from he ▸ log_mul hx hpos.ne']
  unfold z; ring

-- Write a = 1/log x, r = log(log x)/log x. In the reciprocal expansion we must keep r³,
-- but can absorb r⁴ in the smaller mixed error r a².
private lemma reciprocal_ratio_expansion {v a r : ℝ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (ha : a =O[atTop] r) (hr₄ : (fun x => r x ^ 4) =O[atTop] fun x => r x * a x ^ 2)
    (h : (fun x => v x - 1 - (-r x + a x ^ 2)) =O[atTop] fun x => a x ^ 3) :
    (fun x => 1 / v x - (1 + r x + (r x ^ 2 - a x ^ 2) + r x ^ 3)) =O[atTop]
      fun x => r x * a x ^ 2 := by
  let P (x : ℝ) := 1 + r x + (r x ^ 2 - a x ^ 2) + r x ^ 3
  have hr₁ := isBigO_refl r atTop
  have hr₂ : (fun x => r x ^ 2) =O[atTop] r := by simpa [sq] using hr₁.mul (hr.isBigO_one ℝ)
  have hr₃ : (fun x => r x ^ 3) =O[atTop] r := by
    simpa [pow_succ] using hr₂.mul (hr.isBigO_one ℝ)
  have ha₂ := (ha.pow 2).trans hr₂
  have hv : (fun x => v x - 1) =O[atTop] r :=
    ((h.trans ((ha.pow 3).trans hr₃)).add (hr₁.neg_left.add ha₂)).congr_left (fun x => by ring)
  have hP : (fun x => P x - 1) =O[atTop] r :=
    ((hr₁.add (hr₂.sub ha₂)).add hr₃).congr_left (fun x => by unfold P; ring)
  have hv₁ : Tendsto v atTop (𝓝 1) := by
    simpa using (hv.trans_tendsto hr).add_const 1
  have hP₁ : Tendsto P atTop (𝓝 1) := by
    simpa using (hP.trans_tendsto hr).add_const 1
  have ha₃ : (fun x => a x ^ 3) =O[atTop] fun x => r x * a x ^ 2 :=
    (ha.mul ((isBigO_refl a atTop).pow 2)).congr_left fun x => by ring
  have hE := ((h.trans ha₃).mul (hP₁.isBigO_one ℝ)).congr_right (fun x => mul_one _)
  have hQ := (hP.add hr₁).mul ((isBigO_refl a atTop).pow 2)
  have hprod : (fun x => 1 - v x * P x) =O[atTop] fun x => r x * a x ^ 2 :=
    ((hr₄.sub hE).sub hQ).congr_left (fun x => by unfold P; ring)
  refine (hprod.mul ((hv₁.inv₀ one_ne_zero).isBigO_one ℝ)).congr' ?_
    (Eventually.of_forall fun x => mul_one _)
  filter_upwards [hv₁.eventually_ne one_ne_zero] with x hx
  change (1 - v x * P x) * (v x)⁻¹ = 1 / v x - P x
  field_simp

/-- **Logarithmic expansions of the prime counting function.** Let $\pi(x)$ be the number of
primes $p \le x$. As $x \to \infty$,

$$
\log \pi(x) = \log x - \log \log x + \frac{1}{\log x} + \frac{3}{2 (\log x)^2} +
O\left(\frac{1}{(\log x)^3}\right),
$$

$$
\log \log \pi(x) = \log \log x - \frac{\log \log x}{\log x} -
\frac{(\log \log x)^2}{2 (\log x)^2} + \frac{1}{(\log x)^2} +
O\left(\frac{(\log \log x)^3}{(\log x)^3}\right),
$$

and

$$
\frac{1}{\log \pi(x)} - \frac{1}{\log x}\left(1 + \frac{\log \log x}{\log x} +
\frac{(\log \log x)^2 - 1}{(\log x)^2} + \frac{(\log \log x)^3}{(\log x)^3}\right) =
O\left(\frac{\log \log x}{(\log x)^4}\right).
$$

The last expansion is the paper's form, whose error term $O(\log \log x / (\log x)^3)$ sits
inside the parentheses, multiplied out by the factor $1/\log x$.

Source: Paul Kinlaw, Megan Triplett, and William Tripp, *Almost Primes of Almost Prime Index*,
INTEGERS 24 (2024), Article A99, Lemma 5 (`integers-2024-A99-lem-5`). -/
public theorem log_primeCounting_asymptotics :
    ((fun x : ℝ => Real.log (Nat.primeCounting ⌊x⌋₊) -
        (Real.log x - Real.log (Real.log x) + 1 / Real.log x + 3 / (2 * Real.log x ^ 2)))
      =O[atTop] fun x => 1 / Real.log x ^ 3) ∧
    ((fun x : ℝ => Real.log (Real.log (Nat.primeCounting ⌊x⌋₊)) -
        (Real.log (Real.log x) - Real.log (Real.log x) / Real.log x -
          Real.log (Real.log x) ^ 2 / (2 * Real.log x ^ 2) + 1 / Real.log x ^ 2))
      =O[atTop] fun x => Real.log (Real.log x) ^ 3 / Real.log x ^ 3) ∧
    ((fun x : ℝ => 1 / Real.log (Nat.primeCounting ⌊x⌋₊) -
        1 / Real.log x * (1 + Real.log (Real.log x) / Real.log x +
          (Real.log (Real.log x) ^ 2 - 1) / Real.log x ^ 2 +
          Real.log (Real.log x) ^ 3 / Real.log x ^ 3))
      =O[atTop] fun x => Real.log (Real.log x) / Real.log x ^ 4) := by
  let p (x : ℝ) := (Nat.primeCounting ⌊x⌋₊ : ℝ)
  let a (x : ℝ) := 1 / log x
  let r (x : ℝ) := log (log x) / log x
  let v (x : ℝ) := log (p x) / log x
  have ha : Tendsto a atTop (𝓝 0) := by
    simpa [a, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp tendsto_log_atTop
  have hr : Tendsto r atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_log_atTop
  have h₁ := isBigO_refl a atTop
  have har : a =O[atTop] r := by
    apply IsBigO.of_bound'
    filter_upwards [tendsto_log_atTop.eventually (tendsto_log_atTop.eventually
      (eventually_ge_atTop 1))] with x hx
    unfold a r
    rw [norm_div, norm_div, norm_one]
    exact div_le_div_of_nonneg_right (hx.trans (le_abs_self _)) (norm_nonneg _)
  have hq : ∀ᶠ x : ℝ in atTop, x / log x ≠ 0 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact (div_pos (zero_lt_one.trans hx) (log_pos hx)).ne'
  have hlog : (fun x => log (p x) - (log x - log (log x) + a x + 3 / 2 * a x ^ 2))
      =O[atTop] fun x => a x ^ 3 := by
    refine (log_ratio_expansion (p := p) hq ha h₁ ((h₁.pow 2).const_mul_left 2)
      primeCounting_scaled).congr' ?_ .rfl
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    rw [log_div (zero_lt_one.trans hx).ne' (log_pos hx).ne']
    ring
  have hv : (fun x => v x - 1 - (-r x + a x ^ 2)) =O[atTop] fun x => a x ^ 3 := by
    have he := (hlog.mul (ha.isBigO_one ℝ)).congr_right (fun x => mul_one _)
    refine (he.add ((h₁.pow 3).const_mul_left (3 / 2))).congr' ?_ .rfl
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hl := log_pos hx
    unfold a r v
    field_simp
    ring
  refine ⟨hlog.congr (fun x => ?_) (fun x => ?_), ?_, ?_⟩
  · unfold a p; ring
  · unfold a; ring
  · have hq' : ∀ᶠ x in atTop, log x ≠ 0 := tendsto_log_atTop.eventually_ne_atTop 0
    have h := log_ratio_expansion (p := fun x => log (p x)) hq' hr
      (isBigO_refl r atTop).neg_left (har.pow 2) (hv.trans (har.pow 3))
    exact h.congr (fun x => by unfold a r p; ring) (fun x => by unfold r; ring)
  · have h₄ : (fun x => r x ^ 4) =O[atTop] fun x => r x * a x ^ 2 := by
      have h₃ := (Real.isLittleO_pow_log_id_atTop (n := 3)).isBigO.comp_tendsto tendsto_log_atTop
      refine (h₃.mul (isBigO_refl (fun x => r x * a x ^ 3) atTop)).congr' ?_ ?_
      · exact Eventually.of_forall (fun x => by simp only [Function.comp_apply, r, a]; ring)
      · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
        have hl := log_pos hx
        simp only [Function.comp_apply, id, a]
        field_simp
    have h := reciprocal_ratio_expansion hr har h₄ hv
    refine (h.mul h₁).congr' ?_ (Eventually.of_forall (fun x => by unfold a r; ring))
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hl := log_pos hx
    unfold v p r a
    rw [sub_mul, one_div (log _ / _), inv_div, div_mul_div_comm, mul_one, mul_comm _ (log x),
      ← div_div, div_self hl.ne']
    ring

end MetaMathlibExt
