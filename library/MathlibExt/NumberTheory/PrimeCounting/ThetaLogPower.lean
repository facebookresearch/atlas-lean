/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeCounting.NormalizedThetaError
import MathlibExt.NumberTheory.PrimeCounting.ThetaLogLog
import MathlibExt.NumberTheory.PrimeCounting.ThetaTransformStrip
import MathlibExt.Analysis.LaplaceTransform.NewmanTauberian
import MathlibExt.Analysis.LaplaceTransform.BasicProperties
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# A power saving in logarithmic coordinates for Chebyshev's theta function

Use a finite difference of order 28 on the Laplace transform. It suppresses the contour
error at height `u ^ 12` while the corresponding weight stays bounded below near `u ^ 2`.
-/

open Filter Set Metric MeasureTheory Chebyshev

namespace MetaMathlibExt.ThetaEstimate

private def Strip (G : ℂ → ℂ) (R r M : ℝ) : Prop :=
  ∀ z : ℂ, |z.re| ≤ r → |z.im| ≤ R + r → AnalyticAt ℂ G z ∧ ‖G z‖ ≤ M

private lemma Strip.step {G : ℂ → ℂ} {R r M h δ : ℝ}
    (hg : Strip G R (r + 2 * δ) M) (hd : 0 < δ) (hh : 0 < h) (hle : h ≤ δ) :
    Strip (fun z => G z - G (z + h)) R r (M / δ * h) := by
  intro z hz hi
  have sub (w : ℂ) (hw : ‖w - z‖ ≤ 2 * δ) : AnalyticAt ℂ G w ∧ ‖G w‖ ≤ M := by
    have h1 := (Complex.abs_re_le_norm _).trans hw
    have h2 := (Complex.abs_im_le_norm _).trans hw
    rw [Complex.sub_re] at h1
    rw [Complex.sub_im] at h2
    exact hg _ (by linarith [abs_sub_abs_le_abs_sub w.re z.re])
      (by linarith [abs_sub_abs_le_abs_sub w.im z.im])
  have hnorm : ‖z + ↑h - z‖ = h := by simp [abs_of_pos hh]
  have hz' := sub z (by simp; linarith)
  have ht : AnalyticAt ℂ (fun w : ℂ => w + h) z := analyticAt_id.add analyticAt_const
  refine ⟨hz'.1.sub ((sub (z + h) (by linarith)).1.comp (f := fun w : ℂ => w + h) ht), ?_⟩
  have hb : z + ↑h ∈ closedBall z δ := by rwa [mem_closedBall, dist_eq_norm, hnorm]
  rw [norm_sub_rev]
  conv_rhs => rw [← hnorm]
  refine Convex.norm_image_sub_le_of_norm_deriv_le (fun w hw => (sub w ?_).1.differentiableAt)
    (fun w hw => ?_) (convex_closedBall z δ) (mem_closedBall_self hd.le) hb
  · rw [mem_closedBall, dist_eq_norm] at hw; linarith
  · rw [mem_closedBall, dist_eq_norm] at hw
    have hc (v : ℂ) (hv : v ∈ closedBall w δ) := sub v (by
      rw [mem_closedBall, dist_eq_norm] at hv
      linarith [norm_sub_le_norm_sub_add_norm_sub v w z])
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hd
    · apply DifferentiableOn.diffContOnCl
      rw [closure_ball _ hd.ne']
      exact fun v hv => (hc v hv).1.differentiableAt.differentiableWithinAt
    · exact fun v hv => (hc v (sphere_subset_closedBall hv)).2

private noncomputable def weighted (h : ℝ) (j : ℕ) (t : ℝ) :=
  (1 - Real.exp (-h * t)) ^ j * normalizedThetaError t

private lemma differences {R r M h δ : ℝ} (hd : 0 < δ) (hh : 0 < h) (hle : h ≤ δ)
    (j : ℕ) (hg : Strip normalizedThetaErrorContinuation R (r + j * (2 * δ)) M) :
    ∃ G : ℂ → ℂ, (∀ z : ℂ, 0 < z.re → HasLaplace (fun t => (weighted h j t : ℂ)) z (G z)) ∧
      (∀ z : ℂ, 0 ≤ z.re → AnalyticAt ℂ G z) ∧ Strip G R r (M * (h / δ) ^ j) := by
  induction j generalizing r with
  | zero =>
    refine ⟨normalizedThetaErrorContinuation, ?_, fun z hz =>
      normalizedThetaErrorContinuation_analyticOn z hz, ?_⟩
    · simpa [weighted] using hasLaplace_normalizedThetaError
    · simpa using hg
  | succ j ih =>
    rw [Nat.cast_succ, show r + (↑j + 1) * (2 * δ) = r + 2 * δ + j * (2 * δ) by ring] at hg
    obtain ⟨G, hG, ha, hs⟩ := ih hg
    refine ⟨fun z => G z - G (z + h), ?_, ?_, ?_⟩
    · intro z hz
      have a := hG z hz
      have b := (hasLaplace_exp_smul_iff z (-↑h) (G (z + h))).mpr
        (by rw [sub_neg_eq_add]; exact hG _ (by simp; linarith))
      have e := hasLaplace_sub a.1 b.1
      rw [a.2, b.2] at e
      convert e using 1
      funext t
      simp only [Pi.sub_apply, smul_eq_mul, weighted, pow_succ, Complex.ofReal_mul,
        Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_neg, Complex.ofReal_exp]
      ring
    · intro z hz
      exact (ha z hz).sub ((ha (z + h) (by simp; linarith)).comp
        (f := fun w : ℂ => w + h) (analyticAt_id.add analyticAt_const))
    · convert hs.step hd hh hle using 1
      rw [pow_succ]; ring

private lemma kernel {G : ℂ → ℂ} {R δ M : ℝ} (hd : 0 < δ) (hle : δ < R)
    (hs : Strip G R δ M) (hm : M ≤ δ / R ^ 2)
    (z : ℂ) (hl : -δ ≤ z.re) (hr : z.re ≤ 0) (hi : |z.im| ≤ R)
    (he : z.re = -δ ∨ |z.im| = R) :
    ‖G z * ((1 + z ^ 2 / (R : ℂ) ^ 2) / z)‖ ≤ 5 / R ^ 2 := by
  have hR := hd.trans hle
  have ha : |z.re| ≤ δ := by rw [abs_of_nonpos hr]; linarith
  have hn : δ ≤ ‖z‖ := by
    rcases he with h | h
    · simpa [h, abs_of_pos hd] using Complex.abs_re_le_norm z
    · exact hle.le.trans (h ▸ Complex.abs_im_le_norm z)
  have hu : ‖z‖ ≤ 2 * R := by linarith [Complex.norm_le_abs_re_add_abs_im z]
  have hq : ‖z ^ 2 / (R : ℂ) ^ 2‖ ≤ 4 := by
    rw [norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      div_le_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ (norm_nonneg z) hu 2]
  have hnum := (norm_add_le (1 : ℂ) (z ^ 2 / (R : ℂ) ^ 2)).trans
    (add_le_add (norm_one.trans_le le_rfl) hq)
  have hgz := (hs _ ha (by linarith)).2.trans hm
  rw [norm_mul, norm_div]
  calc
    _ ≤ δ / R ^ 2 * ((1 + 4) / δ) := by gcongr
    _ = _ := by field_simp; ring

private lemma weight_bounds {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) :
    0 ≤ 1 - Real.exp (-h * t) ∧ 1 - Real.exp (-h * t) ≤ 1 := by
  exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hh.le) ht)), sub_le_self _ (Real.exp_pos _).le⟩

private lemma meas (h : ℝ) (j : ℕ) : Measurable (weighted h j) := by
  unfold weighted
  exact Measurable.mul (by fun_prop) measurable_normalizedThetaError

private lemma integral_bound_weighted : ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∃ A : ℝ,
    ∀ U : ℝ, T - 1 ≤ U →
      |A - ∫ t in (0 : ℝ)..U, weighted (1 / T) 28 t| ≤ C * (1 / T ^ 3) ^ 2 := by
  let B := Real.log 4 + 1
  have hB : 0 < B := by unfold B; positivity
  refine ⟨20 * B + 20, by positivity, ?_⟩
  filter_upwards [Real.tendsto_sqrt_atTop.eventually transform_strip,
    Real.tendsto_sqrt_atTop.eventually_ge_atTop 2, eventually_ge_atTop 4] with T hs hu hT
  let u := Real.sqrt T
  let R := u ^ 12
  let δ := 1 / u
  let h := 1 / T
  change 2 ≤ u at hu
  have hsq : u ^ 2 = T := Real.sq_sqrt (by linarith)
  have hu1 : 1 ≤ u := by linarith
  have hR : 2 ≤ R := hu.trans (le_self_pow₀ hu1 (by decide))
  have hd : 0 < δ := by unfold δ; positivity
  have hh : 0 < h := by unfold h; positivity
  have hδ : δ < R := lt_of_le_of_lt (one_div_le_one_div_of_le zero_lt_one hu1) (by linarith)
  have hle : h ≤ δ := one_div_le_one_div_of_le (by linarith) (by nlinarith)
  have hstrip : Strip normalizedThetaErrorContinuation R (δ + (28 : ℕ) * (2 * δ)) (u ^ 2) := by
    rw [show δ + (28 : ℕ) * (2 * δ) = 57 * (1 / u) by push_cast; unfold δ; ring]
    exact hs
  obtain ⟨G, hG, ha, hg⟩ := differences hd hh hle 28 hstrip
  have hm : u ^ 2 * (h / δ) ^ 28 ≤ δ / R ^ 2 := by
    have hhu : h / δ = 1 / u := by unfold h δ; rw [← hsq]; field_simp
    rw [hhu]
    unfold δ R
    field_simp
    exact hu1
  refine ⟨(G 0).re, fun U hU => ?_⟩
  have hU' : 1 ≤ U := by linarith
  have bound (t : ℝ) (ht : 0 ≤ t) : ‖(weighted h 28 t : ℂ)‖ ≤ B := by
    rw [Complex.norm_real, Real.norm_eq_abs, weighted, abs_mul,
      abs_of_nonneg (pow_nonneg (weight_bounds hh ht).1 _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (weight_bounds hh ht).1
      (weight_bounds hh ht).2)).trans (abs_normalizedThetaError_le t)
  have hn := newman_tauberian_bound _ B
    (Complex.measurable_ofReal.comp (meas h 28)).aestronglyMeasurable hB.le bound G hG
    R δ (5 / R ^ 2) U hd hδ (by positivity) (by linarith)
    (fun z hl _ hi => (le_total 0 z.re).elim (ha z) (fun hr =>
      (hg _ (abs_le.mpr ⟨hl, by linarith⟩) (by linarith)).1)) (kernel hd hδ hg hm)
  simp only [Function.comp_apply, intervalIntegral.integral_ofReal] at hn
  have hR0 : 0 < R := by linarith
  have he : Real.exp (-δ * U) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have heq : (1 / T ^ 3) ^ 2 = 1 / R := by unfold R; rw [← hsq]; ring
  rw [heq]
  let v := G 0 - ((∫ t in (0 : ℝ)..U, weighted h 28 t : ℝ) : ℂ)
  refine (Complex.abs_re_le_norm v).trans ((le_mul_of_one_le_left (norm_nonneg v)
    (show 1 ≤ 2 * Real.pi by linarith [Real.two_le_pi])).trans (hn.trans ?_))
  calc
    _ ≤ 20 * B / R + 2 * (5 / R ^ 2) / 1 + 2 * R * (5 / R ^ 2) * 1 := by gcongr
    _ ≤ _ := by field_simp; linarith

private lemma integrable (h a b : ℝ) : IntervalIntegrable (weighted h 28) volume a b := by
  exact (integrableH a b).continuousOn_mul (by fun_prop)

/-- There exists a real constant `C > 0` such that for all sufficiently large real `T`,
the normalized Chebyshev error `θ(exp T) exp(−T) − 1` has absolute value at most `C / T³`. -/
public theorem normalizedThetaError_bound : ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
    |normalizedThetaError T| ≤ C / T ^ 3 := by
  obtain ⟨C, hC, h⟩ := integral_bound_weighted
  let m := (1 - Real.exp (-(1 / 2))) ^ 28
  have hm : 0 < m := pow_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))) _
  have hlog := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
  refine ⟨2 * C / m + Real.log 4, by positivity, ?_⟩
  filter_upwards [h, eventually_ge_atTop 2] with T ht hT
  obtain ⟨A, hA⟩ := ht
  let d := 1 / T ^ 3
  let w := weighted (1 / T) 28
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 1 := one_div_le_one_div_of_le zero_lt_one
    (one_le_pow₀ (by linarith)) |>.trans_eq one_div_one
  have hw (t : ℝ) (ht : T - d ≤ t) : m ≤ (1 - Real.exp (-(1 / T) * t)) ^ 28 := by
    apply pow_le_pow_left₀ (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num)))
    gcongr
    rw [neg_mul, neg_le_neg_iff, one_div T, inv_mul_eq_div, le_div_iff₀ (by linarith)]
    linarith
  have hshort (a b : ℝ) (ha : T - 1 ≤ a) (hb : T - 1 ≤ b) :
      -(2 * C * d ^ 2) ≤ (∫ t in a..b, w t) ∧ (∫ t in a..b, w t) ≤ 2 * C * d ^ 2 := by
    rw [← intervalIntegral.integral_interval_sub_left (integrable (1 / T) 0 b)
      (integrable (1 / T) 0 a)]
    dsimp [d]
    constructor <;> linarith [abs_le.mp (hA a ha), abs_le.mp (hA b hb)]
  have hc : (2 * C / m + Real.log 4) / T ^ 3 = 2 * C / m * d + Real.log 4 * d := by
    unfold d; ring
  have he : m * (2 * C / m * d) = 2 * C * d := by field_simp
  rw [hc, abs_le]
  constructor
  · by_contra! hlt
    have hneg : normalizedThetaError T + Real.log 4 * d < 0 := by
      linarith [show 0 < 2 * C / m * d by positivity]
    have hb := intervalIntegral.integral_mono_on (show T - d ≤ T by linarith)
      (integrable (1 / T) _ _) (intervalIntegrable_const
        (c := m * (normalizedThetaError T + Real.log 4 * d))) (fun t ht => by
          have ht' : normalizedThetaError t ≤ normalizedThetaError T + Real.log 4 * d := by
            linarith [slow_decrease ht.2, mul_le_mul_of_nonneg_left ht.1 hlog]
          exact (mul_le_mul_of_nonpos_right (hw t ht.1) (ht'.trans hneg.le)).trans
            (mul_le_mul_of_nonneg_left ht' hm.le))
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel] at hb
    have h1 := mul_lt_mul_of_pos_left hlt (mul_pos hd hm)
    have h2 := (hshort (T - d) T (by linarith) (by linarith)).1
    unfold w at h2
    linarith [congrArg (fun v => d * v) he]
  · by_contra! hlt
    have hpos : 0 < normalizedThetaError T - Real.log 4 * d := by
      linarith [show 0 < 2 * C / m * d by positivity]
    have hb := intervalIntegral.integral_mono_on (show T ≤ T + d by linarith)
      (intervalIntegrable_const (c := m * (normalizedThetaError T - Real.log 4 * d)))
      (integrable (1 / T) _ _) (fun t ht => by
        have ht' : normalizedThetaError T - Real.log 4 * d ≤ normalizedThetaError t := by
          linarith [slow_decrease ht.1, mul_le_mul_of_nonneg_left ht.2 hlog]
        exact mul_le_mul (hw t (by linarith [ht.1])) ht' hpos.le (hm.le.trans
          (hw t (by linarith [ht.1]))))
    rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at hb
    have h1 := mul_lt_mul_of_pos_left hlt (mul_pos hd hm)
    have h2 := (hshort T (T + d) (by linarith) (by linarith)).2
    unfold w at h2
    linarith [congrArg (fun v => d * v) he]

end MetaMathlibExt.ThetaEstimate
