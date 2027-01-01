/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Geometry.KLSSubpolynomialBound.Internal.Gradient
public import MathlibExt.Probability.Geometry.KLSSubpolynomialBound.Internal.Profile
import MathlibExt.Probability.Geometry.KLSSubpolynomialBound.Internal.Calculus
import MathlibExt.Probability.Geometry.KLSSubpolynomialBound.Internal.MidpointMoments
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# A functional isoperimetric inequality for Gaussian tilts

Let `μ` have bounded support, and suppose that all its Gaussian tilts satisfy the midpoint
integral inequality. For a smooth function with values in `[0, 1]` we bound the profile of the
variance proxy `M (1 - M)` of its localized expectation `M` at time `t` by `16 / √t` times the
localized expectation of the norm of the gradient, up to a term that only sees the points where
the function is neither `0` nor `1`.
-/

open MeasureTheory Real Set Filter Topology Finset
open scoped ENNReal RealInnerProductSpace

@[expose] public noncomputable section
namespace MathlibExt.Probability.ThinShell.Localization

variable {n : ℕ} {c : EuclideanSpace ℝ (Fin n)} {t : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin n)

variable {μ : Measure (EuclideanSpace ℝ (Fin n))} {R : ℝ}
  {f g : EuclideanSpace ℝ (Fin n) → ℝ}

variable [IsFiniteMeasure μ] [NeZero μ] (ha : ∀ᵐ x ∂μ, x ∈ Metric.closedBall 0 R)
  (hmid : ∀ (c : EuclideanSpace ℝ (Fin n)) (t : ℝ), MidpointBound (μ.tilted (shellTilt c t)) t)

/-- The vector of the integrals of the coordinates against `μ.tilted (shellTilt c t)`. If `μ ≠ 0`,
the weight `exp (⟪c, x⟫ - t ‖x‖² / 2)` is integrable for `μ` and the coordinates are integrable for
the tilted measure, this is the barycentre of the Gaussian tilt of `μ` at `(c, t)`. -/
def bary (μ : Measure E) (c : E) (t : ℝ) : E := WithLp.toLp 2 fun i => drift μ c t i

include ha

/-- For a nonzero finite measure supported in a ball, the inner product of `θ` with the barycentre
of a Gaussian tilt is the integral of `⟪θ, ·⟫` under the tilt. -/
lemma inner_bary (c : E) (t : ℝ) (θ : E) :
    ⟪θ, bary μ c t⟫ = ∫ y, ⟪θ, y⟫ ∂μ.tilted (shellTilt c t) := by
  have hin (x : E) : ⟪θ, x⟫ = ∑ i, θ i * x i := by
    rw [PiLp.inner_apply]
    exact sum_congr rfl fun i _ => by simp [mul_comm]
  simp_rw [hin]
  rw [integral_finsetSum _ fun i _ => tilted_int ha (by fun_prop) c t]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_const_mul]
  rfl

private lemma bary_mem (c : E) (t : ℝ) : bary μ c t ∈ Metric.closedBall (0 : E) R := by
  have := tilted_prob ha c t
  rw [mem_closedBall_zero_iff]
  have h1 : ⟪bary μ c t, bary μ c t⟫ ≤ ‖bary μ c t‖ * R := by
    rw [inner_bary ha]
    have h2 : (∫ y, ⟪bary μ c t, y⟫ ∂μ.tilted (shellTilt c t)) ≤
        ∫ _ : E, ‖bary μ c t‖ * R ∂μ.tilted (shellTilt c t) := by
      refine integral_mono_ae (tilted_int ha (by fun_prop) c t) (integrable_const _) ?_
      filter_upwards [tilted_ae ha c t] with y hy
      exact (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (by simpa using hy) (norm_nonneg _))
    simpa using h2
  rw [real_inner_self_eq_norm_sq] at h1
  rcases (norm_nonneg (bary μ c t)).eq_or_lt with h0 | h0
  · rw [← h0]
    obtain ⟨x, hx⟩ := (tilted_ae ha c t).exists
    exact (norm_nonneg x).trans (by simpa using hx)
  · nlinarith

include hmid

/-- The covariance of the tilted measure at time `t` is at most `1 / t`. -/
private lemma time_mul_variance_le (c : E) (ht : 0 < t) (θ : E) :
    t * (∫ x, (⟪θ, x⟫ - ∫ y, ⟪θ, y⟫ ∂μ.tilted (shellTilt c t)) ^ 2
      ∂μ.tilted (shellTilt c t)) ≤ ‖θ‖ ^ 2 := by
  have := tilted_prob ha c t
  set m := ∫ y, ⟪θ, y⟫ ∂μ.tilted (shellTilt c t) with hm
  have h := (hmid c t).mul_variance_le ht (fun hf => tilted_int ha hf c t) (tilted_ae ha c t)
    (u := fun x => ⟪θ, x⟫ - m) (g := fun _ => ‖θ‖) (by fun_prop) continuous_const (fun x y => by
      rw [sub_sub_sub_cancel_right, ← inner_sub_right]
      exact real_inner_le_norm _ _)
  rw [integral_sub (tilted_int ha (by fun_prop) c t) (integrable_const _), ← hm] at h
  simpa using h

private lemma time_mul_integral_dist_sq_le (c : E) (ht : 0 < t) :
    t * (∫ x, ‖x - bary μ c t‖ ^ 2 ∂μ.tilted (shellTilt c t)) ≤ n := by
  have := tilted_prob ha c t
  have h1 (i : Fin n) : t * (∫ x : E, (x i - bary μ c t i) ^ 2 ∂μ.tilted (shellTilt c t)) ≤ 1 := by
    have h := time_mul_variance_le ha hmid c ht (EuclideanSpace.single i 1)
    have hns : ‖(EuclideanSpace.single i (1 : ℝ) : E)‖ = 1 := by
      rw [EuclideanSpace.single, PiLp.norm_single, norm_one]
    have e (x : E) : ⟪(EuclideanSpace.single i (1 : ℝ) : E), x⟫ = x i := by
      rw [EuclideanSpace.inner_single_left, map_one, one_mul]
    simp only [e, hns, one_pow] at h
    exact h
  simp_rw [EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply]
  rw [integral_finsetSum _ fun i _ => tilted_int ha (by fun_prop) c t, mul_sum]
  exact (sum_le_sum fun i _ => h1 i).trans (by simp)

private lemma time_mul_integral_dist_four_le (c : E) (ht : 0 < t) :
    t ^ 2 * (∫ x, (‖x - bary μ c t‖ ^ 2) ^ 2 ∂μ.tilted (shellTilt c t)) ≤ 576 * n ^ 2 := by
  have := tilted_prob ha c t
  set b := bary μ c t
  have h := (hmid c t).integral_sq_le ht.le (q := fun x => ‖x - b‖ ^ 2) (by fun_prop)
    (fun _ => sq_nonneg _) (tilted_int ha (by fun_prop) c t) (tilted_int ha (by fun_prop) c t)
    (fun x y => by
      have e : x - b = (2 : ℝ) • ((1 / 2 : ℝ) • (x + y) - b) - (y - b) := by module
      have h1 : ‖x - b‖ ≤ 2 * ‖(1 / 2 : ℝ) • (x + y) - b‖ + ‖y - b‖ := by
        rw [e]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg zero_le_two]
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (2 * ‖(1 / 2 : ℝ) • (x + y) - b‖ - ‖y - b‖)])
  have h2 := time_mul_integral_dist_sq_le ha hmid c ht
  have h0 : 0 ≤ ∫ x, ‖x - b‖ ^ 2 ∂μ.tilted (shellTilt c t) := integral_nonneg fun _ => sq_nonneg _
  have h3 := pow_le_pow_left₀ (mul_nonneg ht.le h0) h2 2
  have h4 := mul_le_mul_of_nonneg_left h (sq_nonneg t)
  rw [mul_pow] at h3
  linarith

/-- For large times, localized expectations of a continuous function are uniformly close to its
value at the barycentre. -/
private lemma exists_time_abs_ev_sub_le (hg : Continuous g) {η : ℝ} (hη : 0 < η) :
    ∃ T₀ > 0, ∀ T ≥ T₀, ∀ c : E, |ev μ g c T - g (bary μ c T)| ≤ η := by
  obtain ⟨G, hG⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn hg.continuousOn
  have hu := (isCompact_closedBall (0 : E) R).uniformContinuousOn_of_continuous hg.continuousOn
  obtain ⟨ρ, hρ, hρη⟩ := Metric.uniformContinuousOn_iff_le.mp hu (η / 2) (half_pos hη)
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG _ (bary_mem ha 0 0))
  refine ⟨4 * G * n / (ρ ^ 2 * η) + 1, by positivity, fun T hT c => ?_⟩
  have hT0 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have := tilted_prob ha c T
  set b := bary μ c T
  have hb : b ∈ Metric.closedBall (0 : E) R := bary_mem ha c T
  have hpt : ∀ x ∈ Metric.closedBall (0 : E) R,
      |g x - g b| ≤ η / 2 + 2 * G / ρ ^ 2 * ‖x - b‖ ^ 2 := by
    intro x hx
    rcases le_total (dist x b) ρ with h | h
    · have h1 := hρη x hx b hb h
      rw [Real.dist_eq] at h1
      have : 0 ≤ 2 * G / ρ ^ 2 * ‖x - b‖ ^ 2 := by positivity
      linarith
    · have h1 : |g x - g b| ≤ 2 * G := by
        have h2 := hG x hx
        have h3 := hG b hb
        rw [Real.norm_eq_abs] at h2 h3
        exact (abs_sub _ _).trans (by linarith)
      have h2 : 1 ≤ ‖x - b‖ ^ 2 / ρ ^ 2 := by
        rw [one_le_div (by positivity)]
        rw [dist_eq_norm] at h
        exact pow_le_pow_left₀ hρ.le h 2
      have h3 : 2 * G ≤ 2 * G / ρ ^ 2 * ‖x - b‖ ^ 2 := by
        calc 2 * G ≤ 2 * G * (‖x - b‖ ^ 2 / ρ ^ 2) := le_mul_of_one_le_right (by positivity) h2
          _ = _ := by ring
      linarith
  have h1 : ev μ g c T - g b = ∫ x, (g x - g b) ∂μ.tilted (shellTilt c T) := by
    rw [integral_sub (tilted_int ha hg c T) (integrable_const _)]
    simp [ev]
  rw [h1]
  have h2 : |∫ x, (g x - g b) ∂μ.tilted (shellTilt c T)| ≤
      ∫ x, (η / 2 + 2 * G / ρ ^ 2 * ‖x - b‖ ^ 2) ∂μ.tilted (shellTilt c T) := by
    refine (abs_integral_le_integral_abs).trans ?_
    refine integral_mono_ae (tilted_int ha (by fun_prop) c T) (tilted_int ha (by fun_prop) c T) ?_
    filter_upwards [tilted_ae ha c T] with x hx using hpt x hx
  refine h2.trans ?_
  rw [integral_add (integrable_const _) (tilted_int ha (by fun_prop) c T), integral_const_mul,
    integral_const, probReal_univ, one_smul]
  have h3 := time_mul_integral_dist_sq_le ha hmid c hT0
  set I := ∫ x, ‖x - b‖ ^ 2 ∂μ.tilted (shellTilt c T)
  have h4 : 2 * G / ρ ^ 2 * I ≤ η / 2 := by
    have h5 : 4 * G * n / (ρ ^ 2 * η) ≤ T := by linarith
    rw [div_le_iff₀ (by positivity)] at h5
    have h6 : 2 * G * (T * I) ≤ 2 * G * n := mul_le_mul_of_nonneg_left h3 (by positivity)
    have h7 : T * (2 * G * I) ≤ T * (ρ ^ 2 * η / 2) := by nlinarith
    have h8 := le_of_mul_le_mul_left h7 hT0
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  linarith

/-- The covariance bilinear form of the tilted measure at time `t` is at most `1 / t`. -/
private lemma time_mul_corr_le (c : E) (ht : 0 < t) (θ φ : E) :
    t * (∫ x, ⟪φ, x - bary μ c t⟫ * ⟪θ, x - bary μ c t⟫ ∂μ.tilted (shellTilt c t)) ≤
      ‖φ‖ * ‖θ‖ := by
  have := tilted_prob ha c t
  set b := bary μ c t with hb
  rcases eq_or_ne φ 0 with rfl | hφ
  · simp
  rcases eq_or_ne θ 0 with rfl | hθ
  · simp
  have hφ' := norm_pos_iff.mpr hφ
  have hθ' := norm_pos_iff.mpr hθ
  have hv (ψ : E) : t * (∫ x, ⟪ψ, x - b⟫ ^ 2 ∂μ.tilted (shellTilt c t)) ≤ ‖ψ‖ ^ 2 := by
    have h := time_mul_variance_le ha hmid c ht ψ
    simp_rw [← inner_bary ha, ← inner_sub_right] at h
    exact h
  set s := ‖θ‖ / ‖φ‖ with hs
  have hs0 : 0 < s := by positivity
  have hle : (∫ x, ⟪φ, x - b⟫ * ⟪θ, x - b⟫ ∂μ.tilted (shellTilt c t)) ≤
      ∫ x, (s / 2 * ⟪φ, x - b⟫ ^ 2 + 1 / (2 * s) * ⟪θ, x - b⟫ ^ 2) ∂μ.tilted (shellTilt c t) := by
    refine integral_mono (tilted_int ha (by fun_prop) c t) (tilted_int ha (by fun_prop) c t)
      fun x => ?_
    simp only
    have h1 : 0 ≤ (s * ⟪φ, x - b⟫ - ⟪θ, x - b⟫) ^ 2 / (2 * s) := by positivity
    have e : (s * ⟪φ, x - b⟫ - ⟪θ, x - b⟫) ^ 2 / (2 * s) = s / 2 * ⟪φ, x - b⟫ ^ 2 +
        1 / (2 * s) * ⟪θ, x - b⟫ ^ 2 - ⟪φ, x - b⟫ * ⟪θ, x - b⟫ := by field_simp; ring
    linarith
  rw [integral_add (tilted_int ha (by fun_prop) c t) (tilted_int ha (by fun_prop) c t),
    integral_const_mul, integral_const_mul] at hle
  have h1 := mul_le_mul_of_nonneg_left hle ht.le
  have h2 := mul_le_mul_of_nonneg_left (hv φ) (show 0 ≤ s / 2 by positivity)
  have h3 := mul_le_mul_of_nonneg_left (hv θ) (show 0 ≤ 1 / (2 * s) by positivity)
  have e : s / 2 * ‖φ‖ ^ 2 + 1 / (2 * s) * ‖θ‖ ^ 2 = ‖φ‖ * ‖θ‖ := by
    rw [hs]
    field_simp
    ring
  linarith

/-- For large times `T`, the product of `T` and the norm of the gradient of a localized expectation
is at most the localized expectation of the norm of the derivative, up to a small error. -/
private lemma exists_time_mul_norm_grad_le (hf : ContDiff ℝ 2 f) {η : ℝ} (hη : 0 < η) :
    ∃ T₀ > 0, ∀ T ≥ T₀, ∀ c : E,
      T * ‖grad μ f c T‖ ≤ ev μ (fun x => ‖fderiv ℝ f x‖) c T + η := by
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf' : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hfc := hf.continuous
  have hf'c := hf'.continuous
  obtain ⟨K, hK⟩ := (hf'.contDiffOn (s := Metric.closedBall (0 : E) R)).exists_lipschitzOnWith
    one_ne_zero (convex_closedBall 0 R) (isCompact_closedBall 0 R)
  have hKn (x z : E) (hx : x ∈ Metric.closedBall (0 : E) R) (hz : z ∈ Metric.closedBall (0 : E) R) :
      ‖fderiv ℝ f x - fderiv ℝ f z‖ ≤ K * ‖x - z‖ := by
    simpa [dist_eq_norm] using hK.dist_le_mul x hx z hz
  set C₀ : ℝ := K * ((n + 576 * n ^ 2) + (1 + n)) / 2 with hC₀
  have hC₀0 : 0 ≤ C₀ := by positivity
  refine ⟨(C₀ / η) ^ 2 + 1, by positivity, fun T hT c => ?_⟩
  have hT0 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hsT : 0 < √T := sqrt_pos.mpr hT0
  have hsT2 : √T ^ 2 = T := sq_sqrt hT0.le
  have := tilted_prob ha c T
  set ν := μ.tilted (shellTilt c T) with hν
  have hi {g : E → ℝ} (hg : Continuous g) : Integrable g ν := tilted_int ha hg c T
  set b := bary μ c T with hbdef
  have hb : b ∈ Metric.closedBall (0 : E) R := bary_mem ha c T
  -- the remainder of the first order expansion at the barycentre
  have hrem (x : E) (hx : x ∈ Metric.closedBall (0 : E) R) :
      |f x - f b - fderiv ℝ f b (x - b)| ≤ K * ‖x - b‖ ^ 2 := by
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ)
      (s := Metric.closedBall (0 : E) R ∩ Metric.closedBall b ‖x - b‖)
      (f := f) (φ := fderiv ℝ f b) (C := K * ‖x - b‖) (x := b) (y := x) (fun z _ => hfd z)
      (fun z hz => (hKn z b hz.1 hb).trans (by
        gcongr
        simpa [dist_eq_norm] using hz.2))
      ((convex_closedBall (0 : E) R).inter (convex_closedBall b ‖x - b‖))
      ⟨hb, Metric.mem_closedBall_self (norm_nonneg _)⟩ ⟨hx, by simp [dist_eq_norm]⟩
    rw [Real.norm_eq_abs] at h
    refine h.trans_eq ?_
    ring
  have hw := time_mul_integral_dist_sq_le ha hmid c hT0
  have hw2 := time_mul_integral_dist_four_le ha hmid c hT0
  rw [← hν, ← hbdef] at hw hw2
  set I := ∫ x, ‖x - b‖ ^ 2 ∂ν
  set I₂ := ∫ x, (‖x - b‖ ^ 2) ^ 2 ∂ν
  have hn1 (y : E) : ‖y‖ ≤ 1 / (2 * √T) + √T / 2 * ‖y‖ ^ 2 := by
    have h1 : 0 ≤ (√T * ‖y‖ - 1) ^ 2 / (2 * √T) := by positivity
    have e : (√T * ‖y‖ - 1) ^ 2 / (2 * √T) = 1 / (2 * √T) + √T / 2 * ‖y‖ ^ 2 - ‖y‖ := by
      field_simp; ring
    linarith
  have hI3 : T * (∫ x, ‖x - b‖ * ‖x - b‖ ^ 2 ∂ν) ≤ (n + 576 * n ^ 2) / (2 * √T) := by
    have h1 : (∫ x, ‖x - b‖ * ‖x - b‖ ^ 2 ∂ν) ≤
        ∫ x, (1 / (2 * √T) * ‖x - b‖ ^ 2 + √T / 2 * (‖x - b‖ ^ 2) ^ 2) ∂ν := by
      refine integral_mono (hi (by fun_prop)) (hi (by fun_prop)) fun x => ?_
      have := mul_le_mul_of_nonneg_right (hn1 (x - b)) (sq_nonneg ‖x - b‖)
      simp only
      linarith
    rw [integral_add (hi (by fun_prop)) (hi (by fun_prop)), integral_const_mul,
      integral_const_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hT0.le
    have h3 := mul_le_mul_of_nonneg_left hw (show 0 ≤ 1 / (2 * √T) by positivity)
    have h4 := mul_le_mul_of_nonneg_left hw2 (show 0 ≤ 1 / (2 * √T) by positivity)
    have e1 : T * (√T / 2 * I₂) = 1 / (2 * √T) * (T ^ 2 * I₂) := by
      nth_rw 1 [show T ^ 2 = √T ^ 2 * T by rw [hsT2]; ring]
      field_simp
    have e2 : (n + 576 * (n : ℝ) ^ 2) / (2 * √T) = 1 / (2 * √T) * n +
        1 / (2 * √T) * (576 * n ^ 2) := by ring
    rw [e2]
    rw [mul_add, e1] at h2
    linarith
  have hgb : ‖fderiv ℝ f b‖ ≤ ev μ (fun x => ‖fderiv ℝ f x‖) c T + K * ((1 + n) / (2 * √T)) := by
    have h1 : (∫ _ : E, ‖fderiv ℝ f b‖ ∂ν) ≤
        ∫ x, (‖fderiv ℝ f x‖ + K * (1 / (2 * √T) + √T / 2 * ‖x - b‖ ^ 2)) ∂ν := by
      refine integral_mono_ae (integrable_const _) (hi (by fun_prop)) ?_
      filter_upwards [tilted_ae ha c T] with x hx
      have h2 := hKn x b hx hb
      have h3 : ‖fderiv ℝ f b‖ ≤ ‖fderiv ℝ f x‖ + ‖fderiv ℝ f x - fderiv ℝ f b‖ := by
        rw [norm_sub_rev]
        exact norm_le_insert' _ _
      have h4 := mul_le_mul_of_nonneg_left (hn1 (x - b)) K.2
      exact h3.trans (add_le_add le_rfl (h2.trans h4))
    rw [integral_const, probReal_univ, one_smul, integral_add (hi (by fun_prop))
      (hi (by fun_prop)), integral_const_mul, integral_add (integrable_const _)
      (hi (by fun_prop)), integral_const_mul, integral_const, probReal_univ, one_smul] at h1
    have h2 : √T / 2 * I ≤ n / (2 * √T) := by
      rw [le_div_iff₀ (by positivity)]
      calc √T / 2 * I * (2 * √T) = √T ^ 2 * I := by ring
        _ ≤ n := by rw [hsT2]; exact hw
    have h3 : K * (1 / (2 * √T) + √T / 2 * I) ≤ K * ((1 + n) / (2 * √T)) := by
      refine mul_le_mul_of_nonneg_left ?_ K.2
      rw [add_div]
      linarith
    change ‖fderiv ℝ f b‖ ≤ (∫ x, ‖fderiv ℝ f x‖ ∂ν) + _
    linarith
  -- the correlation with affine functions
  have hcorr (θ : E) : T * (∫ x, f x * (⟪θ, x⟫ - ∫ y, ⟪θ, y⟫ ∂ν) ∂ν) ≤
      (‖fderiv ℝ f b‖ + K * ((n + 576 * n ^ 2) / (2 * √T))) * ‖θ‖ := by
    set φ := (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f b) with hφ
    have hφn : ‖φ‖ = ‖fderiv ℝ f b‖ := LinearIsometryEquiv.norm_map _ _
    have hφi (y : E) : fderiv ℝ f b y = ⟪φ, y⟫ := by
      rw [hφ, InnerProductSpace.toDual_symm_apply]
    have hzero : (∫ x, ⟪θ, x - b⟫ ∂ν) = 0 := by
      simp_rw [inner_sub_right]
      rw [integral_sub (hi (by fun_prop)) (integrable_const _), integral_const, probReal_univ,
        one_smul, hbdef, inner_bary ha, sub_self]
    have h1 : (∫ x, f x * (⟪θ, x⟫ - ∫ y, ⟪θ, y⟫ ∂ν) ∂ν) ≤
        ∫ x, (f b * ⟪θ, x - b⟫ + (⟪φ, x - b⟫ * ⟪θ, x - b⟫ +
          K * ‖θ‖ * (‖x - b‖ * ‖x - b‖ ^ 2))) ∂ν := by
      refine integral_mono_ae (hi (by fun_prop)) (hi (by fun_prop)) ?_
      filter_upwards [tilted_ae ha c T] with x hx
      rw [hν, ← inner_bary ha, ← hbdef, ← inner_sub_right]
      have h2 := hrem x hx
      rw [hφi] at h2
      have h3 := abs_real_inner_le_norm θ (x - b)
      have h4 : (f x - f b - ⟪φ, x - b⟫) * ⟪θ, x - b⟫ ≤
          (K * ‖x - b‖ ^ 2) * (‖θ‖ * ‖x - b‖) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul h2 h3 (abs_nonneg _) (by positivity)
      linarith
    rw [integral_add (hi (by fun_prop)) (hi (by fun_prop)), integral_add (hi (by fun_prop))
      (hi (by fun_prop)), integral_const_mul, integral_const_mul, hzero, mul_zero, zero_add] at h1
    have h2 := time_mul_corr_le ha hmid c hT0 θ φ
    rw [← hν, ← hbdef, hφn] at h2
    have h3 := mul_le_mul_of_nonneg_left hI3 (show 0 ≤ K * ‖θ‖ by positivity)
    have h4 := mul_le_mul_of_nonneg_left h1 hT0.le
    rw [mul_add] at h4
    linarith
  have hE0 : 0 ≤ ev μ (fun x => ‖fderiv ℝ f x‖) c T := integral_nonneg fun _ => norm_nonneg _
  have hfin : ‖fderiv ℝ f b‖ + K * ((n + 576 * n ^ 2) / (2 * √T)) ≤
      ev μ (fun x => ‖fderiv ℝ f x‖) c T + η := by
    have h1 : C₀ / √T ≤ η := by
      rw [div_le_iff₀ hsT]
      have h2 : C₀ / η ≤ √T := le_sqrt_of_sq_le (by linarith)
      rwa [div_le_iff₀' hη] at h2
    have e : K * ((1 + n) / (2 * √T)) + K * ((n + 576 * (n : ℝ) ^ 2) / (2 * √T)) = C₀ / √T := by
      rw [hC₀]
      field_simp
      ring
    linarith
  have h := norm_grad_le ha hfc c T (C := (ev μ (fun x => ‖fderiv ℝ f x‖) c T + η) / T)
    (by positivity) (fun θ => by
      have h1 := (hcorr θ).trans (mul_le_mul_of_nonneg_right hfin (norm_nonneg θ))
      rw [div_mul_eq_mul_div, le_div_iff₀' hT0]
      exact h1)
  rwa [le_div_iff₀' hT0] at h

/-- **Gradient bound.** The time `t > 0` times the norm of the gradient in the tilt of a
localized expectation is at most the localized expectation of the norm of the derivative. -/
private theorem time_mul_norm_grad_le (hf : ContDiff ℝ 2 f) (c : E) (ht : 0 < t) :
    t * ‖grad μ f c t‖ ≤ ev μ (fun x => ‖fderiv ℝ f x‖) c t := by
  have hfc := hf.continuous
  have hf'c : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨T₀, hT₀, hT₀'⟩ := exists_time_mul_norm_grad_le ha hmid hf (half_pos hη)
  set T := max T₀ (t + 1)
  have htT : t < T := (lt_add_one t).trans_le (le_max_right _ _)
  set W : Fin n → E → ℝ → ℝ := fun i x s => s * cv μ (fun x => x i) f x s with hW
  set h : E → ℝ := fun x => ‖fderiv ℝ f x‖ with hh
  have hhc : Continuous h := hf'c.norm
  have hrn (x : E) (s : ℝ) : rnorm (η / 2) W x s = √((s * ‖grad μ f x s‖) ^ 2 + (η / 2) ^ 2) := by
    rw [rnorm, mul_pow, norm_sq_grad, mul_sum]
    simp only [hW, mul_pow]
  obtain ⟨G, hG⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn hfc.continuousOn
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (mem_closedBall_zero_iff.mp (bary_mem ha 0 0))
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG _ (bary_mem ha 0 0))
  have hcvb (i : Fin n) (x : E) (s : ℝ) : |cv μ (fun x => x i) f x s| ≤ 2 * (R * G) := by
    have hxi (y : E) (hy : y ∈ Metric.closedBall (0 : E) R) : |y i| ≤ R := by
      have h1 := PiLp.norm_apply_le y i
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (by simpa using hy)
    have h1 := ev_abs_le ha (f := fun x : E => x i * f x) (G := R * G) (fun y hy => by
      rw [abs_mul]
      exact mul_le_mul (hxi y hy) (by simpa using hG y hy) (abs_nonneg _) hR0) x s
    have h2 := ev_abs_le ha (f := fun x : E => x i) (G := R) hxi x s
    have h3 := ev_abs_le ha (f := f) (G := G) (fun y hy => by simpa using hG y hy) x s
    unfold cv
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have := mul_le_mul h2 h3 (abs_nonneg _) hR0
    linarith
  have hmax := max_principle (t₀ := t) (T := T)
    (u := fun x s => rnorm (η / 2) W x s - ev μ h x s - η)
    (K := √(n * (T * (2 * (R * G))) ^ 2 + (η / 2) ^ 2)) (M := n * R ^ 2) htT (by positivity)
    ?_ ?_ ?_ ?_ c
  · have h1 : t * ‖grad μ f c t‖ ≤ rnorm (η / 2) W c t := by
      rw [hrn]
      exact le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
    linarith
  · have hc1 : Continuous fun p : E × ℝ => rnorm (η / 2) W p.1 p.2 := by
      unfold rnorm
      refine continuous_sqrt.comp ((continuous_finsetSum _ fun i _ => ?_).add continuous_const)
      exact (continuous_snd.mul (cv_cont ha (by fun_prop) hfc)).pow 2
    exact (hc1.sub (ev_cont ha hhc)).sub continuous_const
  · intro x s hs
    have hE0 : 0 ≤ ev μ h x s := integral_nonneg fun _ => norm_nonneg _
    have h1 : rnorm (η / 2) W x s ≤ √(n * (T * (2 * (R * G))) ^ 2 + (η / 2) ^ 2) := by
      unfold rnorm
      refine sqrt_le_sqrt (add_le_add ?_ le_rfl)
      refine (sum_le_sum fun i _ => ?_).trans (le_of_eq (show (∑ _ : Fin n,
        (T * (2 * (R * G))) ^ 2) = n * (T * (2 * (R * G))) ^ 2 by simp))
      rw [← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      simp only [hW, abs_mul]
      rw [abs_of_pos (ht.trans_le hs.1)]
      exact mul_le_mul hs.2 (hcvb i x s) (abs_nonneg _) (ht.le.trans htT.le)
    linarith
  · intro x
    have h1 := hT₀' T (le_max_left _ _) x
    have h2 : rnorm (η / 2) W x T ≤ T * ‖grad μ f x T‖ + η / 2 := by
      rw [hrn]
      have hp : 0 ≤ T * ‖grad μ f x T‖ := mul_nonneg (ht.le.trans htT.le) (norm_nonneg _)
      rw [sqrt_le_left (by positivity)]
      nlinarith
    linarith
  · intro x s hs _
    have hs0 : 0 < s := ht.trans_le hs.1
    obtain ⟨hr, hop⟩ := op_rnorm_time_grad ha hfc (half_pos hη) x hs0
      (time_mul_variance_le ha hmid x hs0)
    have hr2 := ev_regular ha hhc x s
    have hr3 := regular_const x s η
    refine ⟨(hr.sub hr2).sub hr3, drift μ x s, drift_le ha x s, ?_⟩
    rw [(hr.sub hr2).op_sub hr3, hr.op_sub hr2, ev_op ha hhc, op_const, sub_zero, sub_zero]
    exact hop

omit hmid in
/-- Let `μ` be a nonzero finite measure supported in a ball and `f` a continuous function whose
expectation `M` under every Gaussian tilt lies in `(0, 1)`. Put `v = M (1 - M)`. Then `prof v` is
regular at every `(x, s)`, and its image under the localization operator, with the barycentre of the
tilt as drift, is at least `-2 ‖grad μ f x s‖² / (v √(1 - log v))`. -/
lemma prof_field (hfc : Continuous f) (hM0 : ∀ c t, 0 < ev μ f c t) (hM1 : ∀ c t, ev μ f c t < 1)
    (x : E) (s : ℝ) :
    Regular x s (fun x s => prof (ev μ f x s * (1 - ev μ f x s))) ∧
      -(2 * ‖grad μ f x s‖ ^ 2 / (ev μ f x s * (1 - ev μ f x s) *
        √(ell (ev μ f x s * (1 - ev μ f x s))))) ≤
        op (drift μ x s) x s (fun x s => prof (ev μ f x s * (1 - ev μ f x s))) := by
  have hv (x : E) (s : ℝ) : ev μ f x s * (1 - ev μ f x s) ∈ Ioo (0 : ℝ) 1 := by
    have h2 := hM0 x s
    have h3 := hM1 x s
    exact ⟨mul_pos h2 (by linarith), by nlinarith⟩
  have hr := ev_regular ha hfc x s
  have hr1 := (regular_const x s 1).sub hr
  have hrv := hr.mul hr1
  refine ⟨hrv.comp (S := Ioo 0 1) (φ := prof) (fun x s => hv x s)
    (fun y hy => hasDerivAt_prof hy) (fun y hy => hasDerivAt_prof' hy), ?_⟩
  rw [hrv.op_comp (S := Ioo 0 1) (φ := prof) (fun x s => hv x s)
    (fun y hy => hasDerivAt_prof hy) (fun y hy => hasDerivAt_prof' hy)]
  set M := ev μ f x s with hMdef
  set g := ‖grad μ f x s‖ ^ 2 with hg
  have hslope (i : Fin n) : slopeAt x s (ev μ f) i = grad μ f x s i := ev_slope_cv ha hfc x s i
  have hslope1 (i : Fin n) : slopeAt x s (fun x s => 1 - ev μ f x s) i = -grad μ f x s i := by
    rw [slopeAt_sub (regular_const x s 1) hr, hslope]
    simp [slopeAt]
  have hopv : op (drift μ x s) x s (fun x s => ev μ f x s * (1 - ev μ f x s)) = -g := by
    rw [hr.op_mul hr1, (regular_const x s 1).op_sub hr, ev_op ha hfc, op_const]
    simp only [hslope, hslope1, zero_mul, sub_self, mul_zero, zero_add]
    rw [hg, EuclideanSpace.real_norm_sq_eq, ← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by ring
  have hslv : (∑ i, slopeAt x s (fun x s => ev μ f x s * (1 - ev μ f x s)) i ^ 2) =
      (1 - 2 * M) ^ 2 * g := by
    rw [hg, EuclideanSpace.real_norm_sq_eq, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [hr.slope_mul hr1, hslope, hslope1]
    ring
  rw [hopv, hslv]
  have hM0' := hM0 x s
  have hM1' := hM1 x s
  have hg0 : 0 ≤ g := sq_nonneg _
  exact prof_deriv_bound (hv x s) hg0 (r := (1 - 2 * M) ^ 2 * g) (by positivity)
    (mul_le_of_le_one_left hg0 (by nlinarith))

/-- **A functional isoperimetric inequality.** Let `μ` be a nonzero finite measure supported in a
ball, and suppose that its Gaussian tilt at every `(c, t)` satisfies the midpoint integral
inequality with parameter `t`. Let `f` be twice continuously differentiable with values in `[0, 1]`
such that its expectation `M` under every tilt lies in `(0, 1)`. Then, at every `(c, t)` with
`t > 0`, the profile at `M (1 - M)` is at most `16 / √t` times the expectation of the norm of the
derivative of `f`, plus the expectation of the profile at `f (1 - f)`. -/
theorem prof_ev_le (hf : ContDiff ℝ 2 f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1)
    (hM0 : ∀ c t, 0 < ev μ f c t) (hM1 : ∀ c t, ev μ f c t < 1) (c : E) (ht : 0 < t) :
    prof (ev μ f c t * (1 - ev μ f c t)) ≤
      16 / √t * ev μ (fun x => ‖fderiv ℝ f x‖) c t +
        ev μ (fun x => prof (f x * (1 - f x))) c t := by
  have hfc := hf.continuous
  have hf'c : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  set h : E → ℝ := fun x => ‖fderiv ℝ f x‖ with hh
  have hhc : Continuous h := hf'c.norm
  set Ψ : ℝ → ℝ := fun y => prof (y * (1 - y)) with hΨ
  have hΨc : Continuous Ψ := continuous_prof.comp (by fun_prop)
  set h₂ : E → ℝ := fun x => Ψ (f x) with hh₂
  have hh₂c : Continuous h₂ := hΨc.comp hfc
  have hΨ0 (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : 0 ≤ Ψ y :=
    prof_nonneg (mul_nonneg hy0 (sub_nonneg.mpr hy1))
  have hv (x : E) (s : ℝ) : ev μ f x s * (1 - ev μ f x s) ∈ Ioo (0 : ℝ) 1 := by
    have h2 := hM0 x s
    have h3 := hM1 x s
    exact ⟨mul_pos h2 (by linarith), by nlinarith⟩
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨ρ, hρ, hρη⟩ := Metric.uniformContinuousOn_iff_le.mp
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).uniformContinuousOn_of_continuous hΨc.continuousOn)
    (η / 2) (half_pos hη)
  obtain ⟨T₁, hT₁, hT₁'⟩ := exists_time_abs_ev_sub_le ha hmid hfc hρ
  obtain ⟨T₂, hT₂, hT₂'⟩ := exists_time_abs_ev_sub_le ha hmid hh₂c (half_pos hη)
  set T := max (max T₁ T₂) (t + 1)
  have htT : t < T := (lt_add_one t).trans_le (le_max_right _ _)
  let ψ (s : ℝ) := 16 / √(max s (t / 2))
  have hm0 (s : ℝ) : 0 < max s (t / 2) := (half_pos ht).trans_le (le_max_right _ _)
  have hψc : Continuous ψ :=
    continuous_const.div (by fun_prop) fun s => (sqrt_pos.mpr (hm0 s)).ne'
  have hψ (s : ℝ) (hs : t ≤ s) : ψ s = 16 / √s := by
    unfold ψ
    rw [max_eq_left (by linarith)]
  have hψ0 (s : ℝ) : 0 ≤ ψ s := by unfold ψ; positivity
  have hψd (s : ℝ) (hs : t ≤ s) : HasDerivAt ψ (-(8 / (√s * s))) s := by
    have hs0 : 0 < s := ht.trans_le hs
    have hd : HasDerivAt (fun s => 16 / √s) (-(8 / (√s * s))) s := by
      refine ((hasDerivAt_const s (16 : ℝ)).div ((hasDerivAt_id' s).sqrt hs0.ne')
        (sqrt_pos.mpr hs0).ne').congr_deriv ?_
      have h3 : √s ^ 2 = s := sq_sqrt hs0.le
      rw [h3]
      field_simp
      ring
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds (show t / 2 < s by linarith)] with r hr
    unfold ψ
    rw [max_eq_left hr.le]
  have hmax := max_principle (t₀ := t) (T := T)
    (u := fun x s => prof (ev μ f x s * (1 - ev μ f x s)) - ψ s * ev μ h x s - ev μ h₂ x s - η)
    (K := 1) (M := n * R ^ 2) htT (by positivity) ?_ ?_ ?_ ?_ c
  · simp only [hψ t le_rfl] at hmax
    linarith
  · have hc1 := ev_cont ha hfc
    exact (((continuous_prof.comp (hc1.mul (continuous_const.sub hc1))).sub
      ((hψc.comp continuous_snd).mul (ev_cont ha hhc))).sub (ev_cont ha hh₂c)).sub continuous_const
  · intro x s _
    have h2 := prof_le_one (hv x s)
    have h3 : 0 ≤ ψ s * ev μ h x s :=
      mul_nonneg (hψ0 s) (integral_nonneg fun _ => norm_nonneg _)
    have h4 : 0 ≤ ev μ h₂ x s := integral_nonneg fun y => hΨ0 _ (h0 y) (h1 y)
    linarith
  · intro x
    have h2 := hT₁' T ((le_max_left _ _).trans (le_max_left _ _)) x
    have h3 := hT₂' T ((le_max_right _ _).trans (le_max_left _ _)) x
    have h4 := hρη (ev μ f x T) ⟨(hM0 x T).le, (hM1 x T).le⟩ (f (bary μ x T)) ⟨h0 _, h1 _⟩
      (by rw [Real.dist_eq]; exact h2)
    rw [Real.dist_eq] at h4
    have h5 := (le_abs_self _).trans h4
    have h6 := (neg_abs_le _).trans' (neg_le_neg h3)
    have h7 : 0 ≤ ψ T * ev μ h x T :=
      mul_nonneg (hψ0 T) (integral_nonneg fun _ => norm_nonneg _)
    change prof (ev μ f x T * (1 - ev μ f x T)) - h₂ (bary μ x T) ≤ η / 2 at h5
    linarith
  · intro x s hs _
    have hs0 : 0 < s := ht.trans_le hs.1
    have := tilted_prob ha x s
    set M := ev μ f x s with hMdef
    set v := M * (1 - M) with hvdef
    obtain ⟨hrp, hb⟩ := prof_field ha hfc hM0 hM1 x s
    have hrh := (regular_timeFn x (hψd s hs.1).differentiableAt).mul (ev_regular ha hhc x s)
    have hr2 := ev_regular ha hh₂c x s
    have hr3 := regular_const x s η
    refine ⟨((hrp.sub hrh).sub hr2).sub hr3, drift μ x s, drift_le ha x s, ?_⟩
    rw [((hrp.sub hrh).sub hr2).op_sub hr3, (hrp.sub hrh).op_sub hr2, hrp.op_sub hrh,
      ev_op ha hh₂c, op_const, sub_zero, sub_zero,
      (ev_regular ha hhc x s).op_time_mul _ (hψd s hs.1).differentiableAt, (hψd s hs.1).deriv,
      ev_op ha hhc, mul_zero, add_zero]
    set g := ‖grad μ f x s‖ ^ 2 with hg
    -- the two gradient bounds
    have hv' := hv x s
    have hp0 : 0 < v * √(ell v) := mul_pos hv'.1 (by linarith [one_le_sqrt_ell hv'])
    have hsq : 0 < √s := sqrt_pos.mpr hs0
    have hgr1 : ‖grad μ f x s‖ ≤ 4 / √s * prof v := by
      refine norm_grad_le ha hfc x s (mul_nonneg (by positivity) (prof_nonneg hv'.1.le)) fun θ => ?_
      exact (hmid x s).integral_mul_inner_le_of_pos hs0 (fun hf => tilted_int ha hf x s) hfc h0 h1
        (hM0 x s) (hM1 x s) θ
    have hgr2 := time_mul_norm_grad_le ha hmid hf x hs0
    have h5 : 2 * g / (v * √(ell v)) ≤ 8 / (√s * s) * ev μ h x s := by
      rw [div_le_iff₀ hp0]
      have h6 : g ≤ ‖grad μ f x s‖ * (4 / √s * prof v) := by
        rw [hg, sq]
        exact mul_le_mul_of_nonneg_left hgr1 (norm_nonneg _)
      have h7 : ‖grad μ f x s‖ ≤ ev μ h x s / s := by
        rw [le_div_iff₀' hs0]
        exact hgr2
      have h8 : ‖grad μ f x s‖ * (4 / √s * prof v) ≤ ev μ h x s / s * (4 / √s * prof v) :=
        mul_le_mul_of_nonneg_right h7 (mul_nonneg (by positivity) (prof_nonneg hv'.1.le))
      have e : 8 / (√s * s) * ev μ h x s * (v * √(ell v)) =
          2 * (ev μ h x s / s * (4 / √s * prof v)) := by
        unfold prof
        field_simp
        ring
      rw [e]
      linarith
    linarith

end MathlibExt.Probability.ThinShell.Localization
