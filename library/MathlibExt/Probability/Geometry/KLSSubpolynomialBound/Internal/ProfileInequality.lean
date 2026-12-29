/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Geometry.KLSSubpolynomialBound.Internal.QuadraticRecursion
import MathlibExt.Probability.Geometry.KLSSubpolynomialBound.Internal.Calculus
import MathlibExt.Probability.Geometry.KLSSubpolynomialBound.Internal.MidpointMoments
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A functional isoperimetric inequality for log-concave measures with bounded support

The functional inequality for Gaussian tilts at a positive time is carried back to time zero while
the covariance matrix stays bounded. The profile keeps a factor `√(1 - log v)` at functions with
small mean, which compensates the shorter time interval that such functions require.
-/

open MeasureTheory Real Set Filter Topology Finset Matrix
open scoped ENNReal RealInnerProductSpace

public section
namespace MathlibExt.Probability.ThinShell.Localization

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

variable {μ : Measure (EuclideanSpace ℝ (Fin n))} {R : ℝ} {p f : EuclideanSpace ℝ (Fin n) → ℝ}

/-- The drift of the profile is negligible at values much smaller than the initial value. -/
private lemma ell_mul_prof_le {v v₀ : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) (hv₀ : 0 < v₀)
    (h4 : v₀ ≤ 1 / 4) (h : 8 * ell v₀ ≤ ell v) : ell v * prof v ≤ v₀ / 4 := by
  set u := exp (log v / 4) with hu
  have hu0 : 0 < u := exp_pos _
  have hu4 : u ^ 4 = v := by
    rw [hu, ← exp_nat_mul]
    push_cast
    rw [mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0), exp_log hv.1]
  have h1 := mul_ell_le_one hu0
  have h2 : u * ell v ≤ 4 := by
    have h3 : ell v ≤ 4 * ell u := by
      unfold ell
      rw [hu, log_exp]
      linarith
    have := mul_le_mul_of_nonneg_left h3 hu0.le
    linarith
  have hu2 : u ^ 2 ≤ v₀ ^ 4 := by
    have e1 : u ^ 2 = exp (log v / 2) := by
      rw [hu, ← exp_nat_mul]
      push_cast
      congr 1
      ring
    have e2 : v₀ ^ 4 = exp (4 * log v₀) := by
      rw [← exp_log hv₀, ← exp_nat_mul, log_exp]
      push_cast
      ring_nf
    rw [e1, e2, exp_le_exp]
    unfold ell at h
    linarith
  have hl := one_lt_ell hv
  have hs : √(ell v) ≤ ell v := by
    rw [sqrt_le_left (by linarith)]
    nlinarith
  have h5 : ell v * prof v ≤ u ^ 2 * (u * ell v) ^ 2 := by
    calc ell v * prof v ≤ ell v * (v * ell v) := by
          unfold prof
          have := hv.1
          gcongr
      _ = u ^ 2 * (u * ell v) ^ 2 := by rw [← hu4]; ring
  have h6 : (u * ell v) ^ 2 ≤ 4 ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  have h7 : v₀ ^ 4 ≤ v₀ * (1 / 4) ^ 3 := by
    rw [pow_succ' v₀ 3]
    gcongr
  calc ell v * prof v ≤ u ^ 2 * (u * ell v) ^ 2 := h5
    _ ≤ v₀ ^ 4 * 4 ^ 2 := by gcongr
    _ ≤ v₀ * (1 / 4) ^ 3 * 4 ^ 2 := by gcongr
    _ = v₀ / 4 := by ring

/-- The drift of the weighted profile is nonnegative after a linear correction. -/
private lemma profile_drift_nonneg {v v₀ a J₀ φ D d : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) (hv₀ : 0 < v₀)
    (h4 : v₀ ≤ 1 / 4) (ha0 : 0 < a) (hJ₀ : v₀ ≤ J₀) (hφ0 : 0 < φ) (hφ3 : φ ≤ 3)
    (hd : 16384 * a * J₀ ≤ d) (hD : -(2048 * (8 * a) * (ell v * prof v)) ≤ D) :
    0 ≤ 131072 * a * ell v₀ * φ * prof v + φ * D + d := by
  have hp := prof_nonneg hv.1.le
  have hl := one_lt_ell hv
  have hl₀ := one_lt_ell (v := v₀) ⟨hv₀, by linarith⟩
  have h8 := mul_le_mul_of_nonneg_left hD hφ0.le
  have hJ₀0 : 0 < J₀ := by linarith
  rcases le_total (ell v) (8 * ell v₀) with hvL | hvL
  · have h10 : φ * (ell v * prof v) ≤ φ * (8 * ell v₀ * prof v) := by gcongr
    have h11 := mul_le_mul_of_nonneg_left h10 (show 0 ≤ 2048 * (8 * a) by positivity)
    have h12 : 0 ≤ 16384 * a * J₀ := by positivity
    linarith
  · have h10 := ell_mul_prof_le hv hv₀ h4 hvL
    have h11 : φ * (ell v * prof v) ≤ 3 * (J₀ / 4) :=
      mul_le_mul hφ3 (h10.trans (by linarith)) (by positivity) (by norm_num)
    have h13 : 0 ≤ 131072 * a * ell v₀ * φ * prof v := by positivity
    have h17 := mul_le_mul_of_nonneg_left h11 (show 0 ≤ 2048 * (8 * a) by positivity)
    have h18 : 0 ≤ a * J₀ := by positivity
    linarith

section

variable [IsFiniteMeasure μ] [NeZero μ] (ha : ∀ᵐ x ∂μ, x ∈ Metric.closedBall 0 R)
include ha

private lemma ev_pos (hf : Continuous f) (h0 : ∀ x, 0 ≤ f x) (h : 0 < ∫ x, f x ∂μ) (c : E) (t : ℝ) :
    0 < ev μ f c t := by
  rw [integral_pos_iff_support_of_nonneg h0 (int_cont ha hf)] at h
  have hac : μ ≪ μ.tilted (shellTilt c t) :=
    absolutelyContinuous_tilted (int_cont ha (by unfold shellTilt; fun_prop))
  rw [ev, integral_pos_iff_support_of_nonneg h0 (tilted_int ha hf c t)]
  exact pos_iff_ne_zero.mpr fun h' => h.ne' (hac h')

/-- The gradient of a localized expectation of a function with values in `[0, 1]`, in terms of the
covariance bound and the profile. -/
private lemma two_mul_norm_sq_grad_div_le
    (hmid : ∀ (c : EuclideanSpace ℝ (Fin n)) (t : ℝ), MidpointBound (μ.tilted (shellTilt c t)) t)
    (hf : Continuous f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) (c : E) {t : ℝ} (ht : 0 ≤ t)
    (hM0 : 0 < ev μ f c t) (hM1 : ev μ f c t < 1) {σ : ℝ} (hσ : 0 < σ)
    (hcov : ∀ θ : E, (∫ x, (⟪θ, x⟫ - ∫ y, ⟪θ, y⟫ ∂μ.tilted (shellTilt c t)) ^ 2
      ∂μ.tilted (shellTilt c t)) ≤ σ * ‖θ‖ ^ 2) :
    2 * ‖grad μ f c t‖ ^ 2 / (ev μ f c t * (1 - ev μ f c t) *
      √(ell (ev μ f c t * (1 - ev μ f c t)))) ≤
      2048 * σ * (ell (ev μ f c t * (1 - ev μ f c t)) * prof (ev μ f c t * (1 - ev μ f c t))) := by
  have := tilted_prob ha c t
  set v := ev μ f c t * (1 - ev μ f c t) with hv_def
  have hv : v ∈ Ioo (0 : ℝ) 1 := ⟨mul_pos hM0 (by linarith), by nlinarith⟩
  have hl := one_lt_ell hv
  have hs1 := one_le_sqrt_ell hv
  have hs2 : √(ell v) ^ 2 = ell v := sq_sqrt (by linarith)
  have hv0 := hv.1
  have h2 : ‖grad μ f c t‖ ≤ 32 * √σ * v * ell v := by
    refine norm_grad_le ha hf c t (by positivity) fun θ => ?_
    exact ((hmid c t).zero ht).integral_mul_inner_le (fun hf => tilted_int ha hf c t)
      (tilted_ae ha c t) hσ hcov hf h0 h1 hM0 hM1 θ
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  rw [div_le_iff₀ (by positivity)]
  have e1 : (32 * √σ * v * ell v) ^ 2 = 1024 * σ * v ^ 2 * ell v ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, sq_sqrt hσ.le]
    ring
  have e2 : 2048 * σ * (ell v * prof v) * (v * √(ell v)) = 2 * (1024 * σ * v ^ 2 * ell v ^ 2) := by
    unfold prof
    calc 2048 * σ * (ell v * (v * √(ell v))) * (v * √(ell v)) =
        2048 * σ * v ^ 2 * ell v * √(ell v) ^ 2 := by ring
      _ = _ := by rw [hs2]; ring
  rw [e2, ← e1]
  linarith

/-- The localization operator applied to the barrier for the profile. -/
private lemma barrier_op {J H : E → ℝ → ℝ} {x : E} {s l r d e : ℝ} {φ w g : ℝ → ℝ} {q : ℕ}
    (hφ : HasDerivAt φ (l * φ s) s) (hw : HasDerivAt w (-r * w s) s) (hg : HasDerivAt g (-d) s)
    (hJ : Regular x s J) (hH : Regular x s H) (hHop : op (drift μ x s) x s H = 0) :
    Regular x s (fun x s => φ s * J x s - g s - w s * tr μ q x s - e * H x s) ∧
      op (drift μ x s) x s (fun x s => φ s * J x s - g s - w s * tr μ q x s - e * H x s) =
        l * φ s * J x s + φ s * op (drift μ x s) x s J + d -
          (-r * w s * tr μ q x s + w s * op (drift μ x s) x s (tr μ q)) := by
  have hr1 := (regular_timeFn x hφ.differentiableAt).mul hJ
  have hr2 := regular_timeFn x hg.differentiableAt
  have hr3 := (regular_timeFn x hw.differentiableAt).mul (tr_regular ha q x s)
  have hr4 := hH.const_mul e
  refine ⟨((hr1.sub hr2).sub hr3).sub hr4, ?_⟩
  rw [((hr1.sub hr2).sub hr3).op_sub hr4, (hr1.sub hr2).op_sub hr3, hr1.op_sub hr2,
    hJ.op_time_mul _ hφ.differentiableAt, hφ.deriv, op_timeFn, hg.deriv,
    (tr_regular ha q x s).op_time_mul _ hw.differentiableAt, hw.deriv, hH.op_const_mul, hHop]
  ring

/-- The maximum principle for the barrier of the profile. -/
private lemma prof_barrier_le
    (hmid : ∀ (c : EuclideanSpace ℝ (Fin n)) (t : ℝ), MidpointBound (μ.tilted (shellTilt c t)) t)
    (hp : IsLogConcaveDensity p) (hd : μ = volume.withDensity (fun x => ENNReal.ofReal (p x)))
    {K : ℝ} (hK0 : 0 < K) (hK : KB n K) {a : ℝ} (ha0 : 0 < a) {q : ℕ} (hq : 3 ≤ q)
    (hf : ContDiff ℝ 2 f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1)
    (hM0 : ∀ c t, 0 < ev μ f c t) (hM1 : ∀ c t, ev μ f c t < 1) {T v₀ J₀ : ℝ} (hT0 : 0 < T)
    (hv₀0 : 0 < v₀) (hv₀4 : v₀ ≤ 1 / 4) (hJ₀ : v₀ ≤ J₀) (hlT : 131072 * a * ell v₀ * T ≤ 1) :
    prof (ev μ f 0 0 * (1 - ev μ f 0 0)) ≤ J₀ / 4 +
      3 * exp (q * (q - 1) / 2 * (K * (8 * a)) * T) / (8 * a) ^ q * tr μ q 0 0 +
      exp 1 * (16 / √T * ev μ (fun x => ‖fderiv ℝ f x‖) 0 0 +
        ev μ (fun x => prof (f x * (1 - f x))) 0 0) := by
  have hfc := hf.continuous
  have hf'c : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  set h : E → ℝ := fun x => ‖fderiv ℝ f x‖ with hh
  have hhc : Continuous h := hf'c.norm
  set h₂ : E → ℝ := fun x => prof (f x * (1 - f x)) with hh₂
  have hh₂c : Continuous h₂ := continuous_prof.comp (by fun_prop)
  have hh₂0 (x : E) : 0 ≤ h₂ x := prof_nonneg (mul_nonneg (h0 x) (sub_nonneg.mpr (h1 x)))
  have hL1 := one_lt_ell (v := v₀) ⟨hv₀0, by linarith⟩
  have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hJ₀0 : 0 < J₀ := by linarith
  set l := 131072 * a * ell v₀ with hl
  have hl0 : 0 < l := by positivity
  let φ (s : ℝ) := exp (l * s)
  have hφd (s : ℝ) : HasDerivAt φ (l * φ s) s := by
    unfold φ
    convert ((hasDerivAt_id' s).const_mul l).exp using 1
    ring
  have he : (0 : ℝ) < exp 1 := exp_pos 1
  have he3 : exp 1 < 3 := by linarith [exp_one_lt_d9]
  have hφ1 (s : ℝ) (hs : s ≤ T) : φ s ≤ exp 1 := by
    unfold φ
    rw [exp_le_exp]
    exact (mul_le_mul_of_nonneg_left hs hl0.le).trans hlT
  have hφ0 (s : ℝ) : 0 < φ s := exp_pos _
  set r := q * (q - 1) / 2 * (K * (8 * a)) with hr
  have hr0 : 0 ≤ r := by
    have : 0 ≤ (q : ℝ) - 1 := by linarith
    rw [hr]
    positivity
  let w (s : ℝ) := 3 * exp (r * (T - s)) / (8 * a) ^ q
  have hwd (s : ℝ) : HasDerivAt w (-r * w s) s := by
    unfold w
    refine (((((hasDerivAt_id' s).const_sub T).const_mul r).exp.const_mul 3).div_const
      ((8 * a) ^ q)).congr_deriv ?_
    ring
  have hw0 (s : ℝ) : 0 < w s := by unfold w; positivity
  have hw3 (s : ℝ) (hs : s ≤ T) : 3 / (8 * a) ^ q ≤ w s := by
    unfold w
    gcongr
    exact le_mul_of_one_le_right (by norm_num) (one_le_exp (mul_nonneg hr0 (by linarith)))
  let J (x : E) (s : ℝ) := prof (ev μ f x s * (1 - ev μ f x s))
  have hv (x : E) (s : ℝ) : ev μ f x s * (1 - ev μ f x s) ∈ Ioo (0 : ℝ) 1 := by
    have h2 := hM0 x s
    have h3 := hM1 x s
    exact ⟨mul_pos h2 (by linarith), by nlinarith⟩
  have hJ1 (x : E) (s : ℝ) : J x s ≤ 1 := prof_le_one (hv x s)
  have hJ0 (x : E) (s : ℝ) : 0 ≤ J x s := prof_nonneg (hv x s).1.le
  let H (x : E) (s : ℝ) := 16 / √T * ev μ h x s + ev μ h₂ x s
  have hH0 (x : E) (s : ℝ) : 0 ≤ H x s := by
    have h2 : 0 ≤ ev μ h x s := integral_nonneg fun _ => norm_nonneg _
    have h3 : 0 ≤ ev μ h₂ x s := integral_nonneg hh₂0
    change 0 ≤ 16 / √T * ev μ h x s + ev μ h₂ x s
    positivity
  have hg0 (s : ℝ) (hs : s ≤ T) : 0 ≤ J₀ / 8 * (2 - s / T) := by
    have : s / T ≤ 1 := (div_le_one hT0).mpr hs
    exact mul_nonneg (by positivity) (by linarith)
  have hmax := max_principle (t₀ := 0) (T := T)
    (u := fun x s => φ s * J x s - J₀ / 8 * (2 - s / T) - w s * tr μ q x s - exp 1 * H x s)
    (K := exp 1) (M := n * R ^ 2) hT0 (by positivity) ?_ ?_ ?_ ?_ 0
  · have h2 : φ 0 = 1 := by simp [φ]
    have h7 : w 0 = 3 * exp (r * T) / (8 * a) ^ q := by simp only [w, sub_zero]
    rw [h2, h7, one_mul, zero_div, sub_zero] at hmax
    change J 0 0 ≤ J₀ / 4 + 3 * exp (r * T) / (8 * a) ^ q * tr μ q 0 0 + exp 1 * H 0 0
    linarith
  · have hc1 := ev_cont ha hfc
    have hcJ : Continuous fun p : E × ℝ => J p.1 p.2 :=
      continuous_prof.comp (hc1.mul (continuous_const.sub hc1))
    have hcφ : Continuous φ := by unfold φ; fun_prop
    have hcw : Continuous w := by unfold w; fun_prop
    exact ((((hcφ.comp continuous_snd).mul hcJ).sub (by fun_prop)).sub
      ((hcw.comp continuous_snd).mul (tr_cont ha q))).sub
      (continuous_const.mul ((continuous_const.mul (ev_cont ha hhc)).add (ev_cont ha hh₂c)))
  · intro x s hs
    have h2 := mul_le_mul (hφ1 s hs.2) (hJ1 x s) (hJ0 x s) he.le
    have h3 := hg0 s hs.2
    have h4 := mul_nonneg (hw0 s).le (tr_nonneg ha q x s)
    have h5 := mul_nonneg he.le (hH0 x s)
    linarith
  · intro x
    have h2 := prof_ev_le ha hmid hf h0 h1 hM0 hM1 x hT0
    have h3 : φ T * J x T ≤ exp 1 * H x T := mul_le_mul (hφ1 T le_rfl) h2 (hJ0 x T) he.le
    have h4 := mul_nonneg (hw0 T).le (tr_nonneg ha q x T)
    have h5 := hg0 T le_rfl
    linarith
  · intro x s hs hpos
    -- the trace is small where the function is positive
    have hφs := hφ1 s hs.2.le
    have htr8 : tr μ q x s ≤ (8 * a) ^ q := by
      have h2 := mul_le_mul hφs (hJ1 x s) (hJ0 x s) he.le
      have h3 := hg0 s hs.2.le
      have h5 := mul_nonneg he.le (hH0 x s)
      have h6 : w s * tr μ q x s ≤ 3 := by linarith
      have h8 := (mul_le_mul_of_nonneg_right (hw3 s hs.2.le) (tr_nonneg ha q x s)).trans h6
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h8
      linarith
    obtain ⟨hrJ, hopJ⟩ := prof_field ha hfc hM0 hM1 x s
    have hg : HasDerivAt (fun s => J₀ / 8 * (2 - s / T)) (-(J₀ / 8 / T)) s := by
      refine ((((hasDerivAt_id' s).div_const T).const_sub 2).const_mul (J₀ / 8)).congr_deriv ?_
      ring
    have hrh := (ev_regular ha hhc x s).const_mul (16 / √T)
    obtain ⟨hrU, hopU⟩ := barrier_op ha (q := q) (e := exp 1) (hφd s) (hwd s) hg hrJ
      (hrh.add (ev_regular ha hh₂c x s)) (by
        rw [hrh.op_add (ev_regular ha hh₂c x s), (ev_regular ha hhc x s).op_const_mul,
          ev_op ha hhc, ev_op ha hh₂c, mul_zero, zero_add])
    refine ⟨hrU, drift μ x s, drift_le ha x s, ?_⟩
    rw [hopU]
    have h2 : op (drift μ x s) x s (tr μ q) ≤ (q : ℝ) * (q - 1) / 2 * (K * (8 * a) * tr μ q x s) :=
      op_trace_covM_pow_le ha x s (by positivity)
        (quadBound_tilted ha hp hd hK x hs.1 (by omega) (by positivity) htr8) hq
    have h3 : -r * w s * tr μ q x s + w s * op (drift μ x s) x s (tr μ q) ≤ 0 := by
      have h4 := mul_le_mul_of_nonneg_left h2 (hw0 s).le
      rw [hr]
      linarith
    -- the drift of the profile
    have h5 := two_mul_norm_sq_grad_div_le ha hmid hfc h0 h1 x hs.1 (hM0 x s) (hM1 x s)
      (σ := 8 * a) (by positivity) (variance_le_of_trace ha x s (by omega) (by positivity) htr8)
    have h14 : 16384 * a * J₀ ≤ J₀ / 8 / T := by
      rw [le_div_iff₀ hT0]
      have h15 : 131072 * a * T ≤ 1 := by
        refine le_trans ?_ hlT
        rw [hl]
        have : 0 ≤ 131072 * a * T := by positivity
        nlinarith
      nlinarith
    have h7 := profile_drift_nonneg (hv x s) hv₀0 hv₀4 ha0 hJ₀ (hφ0 s) (hφs.trans he3.le) h14
      (hopJ.trans' (neg_le_neg h5))
    change 0 ≤ l * φ s * J x s + φ s * op (drift μ x s) x s J + J₀ / 8 / T at h7
    linarith

end

/-- The initial weight of the trace is negligible. -/
private lemma initial_weight_le {q : ℕ} {r v₀ a tr₀ : ℝ} (hn : 0 < n) (ha0 : 0 < a) (hv₀ : 0 < v₀)
    (hr : r ≤ q) (htr : tr₀ ≤ n * a ^ q) (hqL : ell v₀ + log (12 * n) ≤ q) :
    3 * exp r / (8 * a) ^ q * tr₀ ≤ v₀ / 4 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : exp r * exp q ≤ 8 ^ q := by
    have h4 : exp q = exp 1 ^ q := by rw [← exp_nat_mul, mul_one]
    calc exp r * exp q ≤ exp q * exp q := by gcongr
      _ = (exp 1 * exp 1) ^ q := by rw [h4, ← mul_pow]
      _ ≤ 8 ^ q := by
          refine pow_le_pow_left₀ (by positivity) ?_ q
          nlinarith [exp_one_lt_d9, exp_pos 1]
  have h2 : 12 * n ≤ v₀ * exp q := by
    have h3 : exp (log (12 * n)) ≤ exp (log v₀ + q) := by
      rw [exp_le_exp]
      unfold ell at hqL
      linarith
    rwa [exp_log (by positivity), exp_add, exp_log hv₀] at h3
  calc 3 * exp r / (8 * a) ^ q * tr₀ ≤ 3 * exp r / (8 * a) ^ q * (n * a ^ q) := by gcongr
    _ = 3 * n * exp r / 8 ^ q := by rw [mul_pow]; field_simp
    _ ≤ v₀ / 4 := by
        rw [div_le_iff₀ (by positivity)]
        have h5 := mul_le_mul_of_nonneg_right h2 (exp_pos r).le
        have h6 := mul_le_mul_of_nonneg_left h1 hv₀.le
        linarith

/-- **A functional isoperimetric inequality, with a constant that depends on the mean.** Let `n ≥ 1`
and `a > 0`, let `μ` be a probability measure on `ℝⁿ` with a log-concave density, bounded support
and covariance at most `a`, and let `f` be twice continuously differentiable with values in `[0, 1]`
and mean `p₀ ∈ (0, 1)`. Put `v = p₀ (1 - p₀)`. If the variance inequality for quadratic forms holds
in dimension `n` with constant `K ≥ 1`, and the integer `q ≥ 3` is at least
`1 - log v + log (12 n)`, then the profile at `v` is at most `6` times the sum of
`16 √(131072 a q K) ∫ ‖f'‖` and the integral of the profile at `f (1 - f)`. -/
theorem prof_integral_le [IsProbabilityMeasure μ] (hn : 0 < n)
    (ha : ∀ᵐ x ∂μ, x ∈ Metric.closedBall 0 R) (hp : IsLogConcaveDensity p)
    (hd : μ = volume.withDensity (fun x => ENNReal.ofReal (p x))) {K : ℝ} (hK1 : 1 ≤ K)
    (hK : KB n K) {a : ℝ} (ha0 : 0 < a)
    (hcov : ∀ θ, (∫ x, (⟪θ, x⟫ - ∫ y, ⟪θ, y⟫ ∂μ) ^ 2 ∂μ) ≤ a * ‖θ‖ ^ 2)
    (hf : ContDiff ℝ 2 f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) (hp0 : 0 < ∫ x, f x ∂μ)
    (hp1 : (∫ x, f x ∂μ) < 1) {q : ℕ} (hq : 3 ≤ q)
    (hqL : ell ((∫ x, f x ∂μ) * (1 - ∫ x, f x ∂μ)) + log (12 * n) ≤ q) :
    prof ((∫ x, f x ∂μ) * (1 - ∫ x, f x ∂μ)) ≤
      6 * (16 * √(131072 * a * q * K) * (∫ x, ‖fderiv ℝ f x‖ ∂μ) +
        ∫ x, prof (f x * (1 - f x)) ∂μ) := by
  have : NeZero μ := ⟨IsProbabilityMeasure.ne_zero μ⟩
  have hmid (c : E) (t : ℝ) : MidpointBound (μ.tilted (shellTilt c t)) t :=
    hp.midpointBound_tilted hd c t
  have hfc := hf.continuous
  have hM0 (c : E) (t : ℝ) : 0 < ev μ f c t := ev_pos ha hfc h0 hp0 c t
  have hM1 (c : E) (t : ℝ) : ev μ f c t < 1 := by
    have := tilted_prob ha c t
    have h2 := ev_pos ha (f := fun x => 1 - f x) (by fun_prop) (fun x => sub_nonneg.mpr (h1 x))
      (by rw [integral_sub (integrable_const _) (int_cont ha hfc)]; simpa using hp1) c t
    rw [ev, integral_sub (integrable_const _) (tilted_int ha hfc c t)] at h2
    simpa [ev] using h2
  set p₀ := ∫ x, f x ∂μ with hp₀
  set v₀ := p₀ * (1 - p₀) with hv₀
  have hv₀m : v₀ ∈ Ioo (0 : ℝ) 1 := ⟨mul_pos hp0 (by linarith), by nlinarith⟩
  have hv₀0 := hv₀m.1
  have hv₀4 : v₀ ≤ 1 / 4 := by nlinarith [sq_nonneg (p₀ - 1 / 2)]
  have hL1 := one_lt_ell hv₀m
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hqL' : ell v₀ ≤ q := by
    have : 0 ≤ log (12 * n) := log_nonneg (by linarith)
    linarith
  have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hK0 : 0 < K := by linarith
  have hJ₀ : v₀ ≤ prof v₀ := le_prof hv₀m
  set T := 1 / (131072 * a * q * K) with hT
  have hT0 : 0 < T := by positivity
  have hsT : 16 / √T = 16 * √(131072 * a * q * K) := by
    rw [hT, one_div, sqrt_inv, div_inv_eq_mul]
  have hlT : 131072 * a * ell v₀ * T ≤ 1 := by
    rw [hT, mul_one_div, div_le_one (by positivity)]
    have h2 : ell v₀ ≤ q * K := by nlinarith
    nlinarith
  have hB := prof_barrier_le ha hmid hp hd hK0 hK ha0 hq hf h0 h1 hM0 hM1 hT0 hv₀0 hv₀4 hJ₀ hlT
  rw [ev_zero f, ev_zero fun x => ‖fderiv ℝ f x‖, ev_zero fun x => prof (f x * (1 - f x)), hsT]
    at hB
  have h6 := initial_weight_le (r := q * (q - 1) / 2 * (K * (8 * a)) * T) hn ha0 hv₀0 (by
    have e : q * (q - 1) / 2 * (K * (8 * a)) * T = 4 * (q - 1) / 131072 := by
      rw [hT]
      field_simp
      ring
    rw [e]
    linarith) (tr_zero_le ha hcov q) hqL
  change prof v₀ ≤ _ at hB
  set Z := 16 * √(131072 * a * q * K) * (∫ x, ‖fderiv ℝ f x‖ ∂μ) +
    ∫ x, prof (f x * (1 - f x)) ∂μ with hZ
  have hZ0 : 0 ≤ Z := by
    have h2 : 0 ≤ ∫ x, ‖fderiv ℝ f x‖ ∂μ := integral_nonneg fun _ => norm_nonneg _
    have h3 : 0 ≤ ∫ x, prof (f x * (1 - f x)) ∂μ := integral_nonneg fun x =>
      prof_nonneg (mul_nonneg (h0 x) (sub_nonneg.mpr (h1 x)))
    positivity
  have h7 : exp 1 * Z ≤ 3 * Z := mul_le_mul_of_nonneg_right (by linarith [exp_one_lt_d9]) hZ0
  linarith

end MathlibExt.Probability.ThinShell.Localization
