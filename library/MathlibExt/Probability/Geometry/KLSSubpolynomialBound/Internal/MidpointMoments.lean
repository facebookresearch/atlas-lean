/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Geometry.ThinShellMoments
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Moment and variance bounds from the midpoint integral inequality

Consequences of the midpoint case of the Prékopa–Leindler inequality: a variance bound for
functions with a midpoint slope bound, exponential moments of affine functions, and a bound for the
eighth moments of affine maps.
-/

open MeasureTheory Real Set Filter Topology Finset
open scoped ENNReal RealInnerProductSpace

public section
namespace MathlibExt.Probability.ThinShell

variable {n : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin n))} {t : ℝ} [IsProbabilityMeasure ν]
local notation "E" => EuclideanSpace ℝ (Fin n)

omit [IsProbabilityMeasure ν] in
/-- The midpoint integral inequality with a nonnegative parameter implies it with parameter `0`. -/
lemma MidpointBound.zero (hν : MidpointBound ν t) (ht : 0 ≤ t) : MidpointBound ν 0 := by
  intro f g h hf hg hh hf0 hg0 hh0 hfi hgi hhi hm
  refine hν f g h hf hg hh hf0 hg0 hh0 hfi hgi hhi fun x y => (hm x y).trans ?_
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (sq_nonneg _)
  rw [zero_mul, zero_div]
  positivity

omit [IsProbabilityMeasure ν] in
/-- If the increments of `u` are bounded by `g` at the midpoint times the distance, then the
product of the exponential integrals of `u` and `-u` is controlled by `g`. -/
private lemma MidpointBound.exp_mul_exp_neg_le (hν : MidpointBound ν t) (ht : 0 < t)
    (hi : ∀ {f : E → ℝ}, Continuous f → Integrable f ν) {u g : E → ℝ} (hu : Continuous u)
    (hg : Continuous g) (h : ∀ x y, u x - u y ≤ g ((1 / 2 : ℝ) • (x + y)) * ‖x - y‖) :
    (∫ x, exp (u x) ∂ν) * (∫ x, exp (-u x) ∂ν) ≤ (∫ x, exp (g x ^ 2 / (2 * t)) ∂ν) ^ 2 := by
  refine hν _ _ _ (by fun_prop) (by fun_prop) (by fun_prop) (fun _ => (exp_pos _).le)
    (fun _ => (exp_pos _).le) (fun _ => (exp_pos _).le) (hi (by fun_prop)) (hi (by fun_prop))
    (hi (by fun_prop)) fun x y => ?_
  rw [← exp_add, sq, ← exp_add, ← exp_add, exp_le_exp]
  have h1 := h x y
  set r := ‖x - y‖
  set a := g ((1 / 2 : ℝ) • (x + y))
  have h2 : a * r ≤ a ^ 2 / t + t * r ^ 2 / 4 := by
    have : 0 ≤ (a - t * r / 2) ^ 2 / t := by positivity
    have e : (a - t * r / 2) ^ 2 / t = a ^ 2 / t + t * r ^ 2 / 4 - a * r := by field_simp; ring
    linarith
  have e : a ^ 2 / (2 * t) + a ^ 2 / (2 * t) = a ^ 2 / t := by field_simp; ring
  linarith

private lemma one_add_sq_div_two_le_cosh (x : ℝ) : 1 + x ^ 2 / 2 ≤ cosh x := by
  have h : (x / 2) ^ 2 ≤ sinh (x / 2) ^ 2 := by
    rcases le_total 0 (x / 2) with hx | hx
    · exact pow_le_pow_left₀ hx (self_le_sinh_iff.mpr hx) 2
    · have h' := pow_le_pow_left₀ (neg_nonneg.mpr hx) (self_le_sinh_iff.mpr (neg_nonneg.mpr hx)) 2
      simpa only [sinh_neg, neg_sq] using h'
  have e : cosh x = cosh (2 * (x / 2)) := by ring_nf
  rw [e, cosh_two_mul, cosh_sq]
  linarith

private lemma integral_quadratic {u : E → ℝ} (h1 : Integrable u ν)
    (h2 : Integrable (fun x => u x ^ 2) ν) (a b c : ℝ) :
    (∫ x, (a + b * u x ^ 2 - c * u x) ∂ν) = a + b * (∫ x, u x ^ 2 ∂ν) - c * ∫ x, u x ∂ν := by
  have h3 : Integrable (fun x => a + b * u x ^ 2) ν := (integrable_const a).add (h2.const_mul b)
  rw [integral_sub h3 (h1.const_mul c), integral_add (integrable_const a) (h2.const_mul b),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]

/-- `1 + Var u` is at most the product of the exponential integrals of `u` and `-u`. -/
private lemma one_add_variance_le (hi : ∀ {f : E → ℝ}, Continuous f → Integrable f ν)
    {u : E → ℝ} (hu : Continuous u) :
    1 + ((∫ x, u x ^ 2 ∂ν) - (∫ x, u x ∂ν) ^ 2) ≤
      (∫ x, exp (u x) ∂ν) * (∫ x, exp (-u x) ∂ν) := by
  have key : ∀ x y : E, 1 + (u x - u y) ^ 2 / 2 ≤
      (exp (u x) * exp (-u y) + exp (-u x) * exp (u y)) / 2 := by
    intro x y
    rw [← exp_add, ← exp_add]
    have h := one_add_sq_div_two_le_cosh (u x - u y)
    rw [cosh_eq] at h
    rwa [show -(u x - u y) = -u x + u y by ring, show u x - u y = u x + -u y by ring] at h
  have hue : Integrable (fun x => exp (u x)) ν := hi (by fun_prop)
  have hun : Integrable (fun x => exp (-u x)) ν := hi (by fun_prop)
  have hu1 : Integrable u ν := hi hu
  have hu2 : Integrable (fun x => u x ^ 2) ν := hi (by fun_prop)
  set P := ∫ x, exp (u x) ∂ν
  set N := ∫ x, exp (-u x) ∂ν
  set m := ∫ x, u x ∂ν
  set s := ∫ x, u x ^ 2 ∂ν
  have step (y : E) :
      1 + (s - 2 * u y * m + u y ^ 2) / 2 ≤ (P * exp (-u y) + N * exp (u y)) / 2 := by
    have hL : (∫ x, (1 + (u x - u y) ^ 2 / 2) ∂ν) = 1 + (s - 2 * u y * m + u y ^ 2) / 2 := by
      have e : (fun x => 1 + (u x - u y) ^ 2 / 2) =
          fun x => (1 + u y ^ 2 / 2) + (1 / 2) * u x ^ 2 - u y * u x := by
        funext x; ring
      rw [e, integral_quadratic hu1 hu2]
      ring
    have hR : (∫ x, (exp (u x) * exp (-u y) + exp (-u x) * exp (u y)) / 2 ∂ν) =
        (P * exp (-u y) + N * exp (u y)) / 2 := by
      rw [integral_div, integral_add (hue.mul_const _) (hun.mul_const _), integral_mul_const,
        integral_mul_const]
    rw [← hL, ← hR]
    exact integral_mono (hi (by fun_prop)) (hi (by fun_prop)) fun x => key x y
  have hL : (∫ y, (1 + (s - 2 * u y * m + u y ^ 2) / 2) ∂ν) = 1 + (s - m ^ 2) := by
    have e : (fun y => 1 + (s - 2 * u y * m + u y ^ 2) / 2) =
        fun y => (1 + s / 2) + (1 / 2) * u y ^ 2 - m * u y := by
      funext x; ring
    rw [e, integral_quadratic hu1 hu2]
    ring
  have hR : (∫ y, (P * exp (-u y) + N * exp (u y)) / 2 ∂ν) = P * N := by
    rw [integral_div, integral_add (hun.const_mul _) (hue.const_mul _), integral_const_mul,
      integral_const_mul]
    ring
  rw [← hL, ← hR]
  exact integral_mono (hi (by fun_prop)) (hi (by fun_prop)) step

/-- **Variance bound from midpoint slopes.** Let `ν` be a probability measure with bounded support
that satisfies the midpoint integral inequality with parameter `t > 0`, and let `u` and `g` be
continuous functions with `u x - u y ≤ g ((x + y) / 2) ‖x - y‖` for all `x, y`. Then `t` times the
variance of `u` is at most the integral of `g ^ 2`. -/
theorem MidpointBound.mul_variance_le (hν : MidpointBound ν t) (ht : 0 < t)
    (hi : ∀ {f : E → ℝ}, Continuous f → Integrable f ν) {R : ℝ}
    (hs : ∀ᵐ x ∂ν, x ∈ Metric.closedBall 0 R) {u g : E → ℝ} (hu : Continuous u)
    (hg : Continuous g) (h : ∀ x y, u x - u y ≤ g ((1 / 2 : ℝ) • (x + y)) * ‖x - y‖) :
    t * ((∫ x, u x ^ 2 ∂ν) - (∫ x, u x ∂ν) ^ 2) ≤ ∫ x, g x ^ 2 ∂ν := by
  set W := (∫ x, u x ^ 2 ∂ν) - (∫ x, u x ∂ν) ^ 2
  set I := ∫ x, g x ^ 2 ∂ν
  obtain ⟨G, hG⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
    ((hg.pow 2).continuousOn)
  have hI0 : 0 ≤ I := integral_nonneg fun _ => sq_nonneg _
  have hgi : Integrable (fun x => g x ^ 2) ν := hi (by fun_prop)
  set Γ := (G / (2 * t)) ^ 2 * exp (G / (2 * t))
  -- the bound at scale `δ`, after Taylor expansion of the right side
  have key : ∀ δ ∈ Ioo (0 : ℝ) 1, W ≤ 2 * (I / (2 * t) + δ ^ 2 * Γ) +
      δ ^ 2 * (I / (2 * t) + δ ^ 2 * Γ) ^ 2 := by
    intro δ hδ
    have hδ0 := hδ.1
    set J := I / (2 * t) + δ ^ 2 * Γ with hJ
    have h1 := hν.exp_mul_exp_neg_le ht hi (u := fun x => δ * u x) (g := fun x => δ * g x)
      (by fun_prop) (by fun_prop) (fun x y => by nlinarith [h x y])
    have h2 := one_add_variance_le hi (u := fun x => δ * u x) (by fun_prop)
    simp only [mul_pow, integral_const_mul] at h1 h2
    have h3 : (∫ x, exp (δ ^ 2 * g x ^ 2 / (2 * t)) ∂ν) ≤ 1 + δ ^ 2 * J := by
      have hpt : ∀ᵐ x ∂ν, exp (δ ^ 2 * g x ^ 2 / (2 * t)) ≤
          (1 + δ ^ 4 * Γ) + δ ^ 2 / (2 * t) * g x ^ 2 := by
        filter_upwards [hs] with x hx
        have hgx : g x ^ 2 ≤ G := by
          simpa [abs_of_nonneg (sq_nonneg (g x))] using hG x hx
        set a := g x ^ 2 / (2 * t)
        have ha0 : 0 ≤ a := by positivity
        have haG : a ≤ G / (2 * t) := by unfold a; gcongr
        have hδ2 : δ ^ 2 ≤ 1 := pow_le_one₀ hδ0.le hδ.2.le
        have hz0 : 0 ≤ δ ^ 2 * a := by positivity
        have hz : exp (δ ^ 2 * a) ≤ 1 + δ ^ 2 * a + (δ ^ 2 * a) ^ 2 * exp (δ ^ 2 * a) := by
          have hh := Real.add_one_le_exp (-(δ ^ 2 * a))
          have hm : exp (-(δ ^ 2 * a)) * exp (δ ^ 2 * a) = 1 := by
            rw [← exp_add, neg_add_cancel, exp_zero]
          have he := exp_pos (δ ^ 2 * a)
          have h4 : exp (δ ^ 2 * a) ≤ 1 + δ ^ 2 * a * exp (δ ^ 2 * a) := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_left h4 hz0]
        have hle : (δ ^ 2 * a) ^ 2 * exp (δ ^ 2 * a) ≤ δ ^ 4 * Γ := by
          have e : (δ ^ 2 * a) ^ 2 * exp (δ ^ 2 * a) = δ ^ 4 * (a ^ 2 * exp (δ ^ 2 * a)) := by ring
          rw [e]
          refine mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ ha0 haG 2)
            (exp_le_exp.mpr ?_) (exp_pos _).le (by positivity)) (by positivity)
          nlinarith
        have e2 : δ ^ 2 * g x ^ 2 / (2 * t) = δ ^ 2 * a := by unfold a; ring
        have e3 : δ ^ 2 / (2 * t) * g x ^ 2 = δ ^ 2 * a := by unfold a; ring
        rw [e2, e3]
        linarith
      refine (integral_mono_ae (hi (by fun_prop)) (hi (by fun_prop)) hpt).trans_eq ?_
      rw [integral_add (integrable_const _) (hgi.const_mul _), integral_const_mul, integral_const,
        probReal_univ, one_smul, hJ]
      ring
    have hJ0 : 0 ≤ J := by positivity
    have h4 : 1 + δ ^ 2 * W ≤ (1 + δ ^ 2 * J) ^ 2 := by
      refine le_trans ?_ (h1.trans
        (pow_le_pow_left₀ (integral_nonneg fun _ => (exp_pos _).le) h3 2))
      refine le_trans (le_of_eq ?_) h2
      unfold W
      ring
    have h5 : δ ^ 2 * W ≤ δ ^ 2 * (2 * J + δ ^ 2 * J ^ 2) := by nlinarith
    exact le_of_mul_le_mul_left h5 (by positivity)
  have hlim : Tendsto (fun δ : ℝ => 2 * (I / (2 * t) + δ ^ 2 * Γ) +
      δ ^ 2 * (I / (2 * t) + δ ^ 2 * Γ) ^ 2) (𝓝[>] 0) (𝓝 (I / t)) := by
    have hc : Continuous fun δ : ℝ => 2 * (I / (2 * t) + δ ^ 2 * Γ) +
        δ ^ 2 * (I / (2 * t) + δ ^ 2 * Γ) ^ 2 := by fun_prop
    have h0 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    convert h0 using 2
    field_simp
    ring
  have hle : W ≤ I / t := ge_of_tendsto hlim
    (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ using key δ hδ)
  rwa [le_div_iff₀' ht] at hle

/-- **Exponential moments of affine functions.** Let `ν` be a probability measure for which all
continuous functions are integrable and that satisfies the midpoint integral inequality with
parameter `t > 0`. Then the exponential integral of a centred affine function with slope `θ` is at
most `exp (‖θ‖ ^ 2 / t)`. -/
theorem MidpointBound.integral_exp_inner_le (hν : MidpointBound ν t) (ht : 0 < t)
    (hi : ∀ {f : E → ℝ}, Continuous f → Integrable f ν) (θ : E) :
    (∫ x, exp (⟪θ, x⟫ - ∫ y, ⟪θ, y⟫ ∂ν) ∂ν) ≤ exp (‖θ‖ ^ 2 / t) := by
  set m := ∫ y, ⟪θ, y⟫ ∂ν
  have hu : Continuous fun x : E => ⟪θ, x⟫ - m := by fun_prop
  have h := hν.exp_mul_exp_neg_le ht hi (u := fun x => ⟪θ, x⟫ - m) (g := fun _ => ‖θ‖) hu
    continuous_const (fun x y => by
      rw [sub_sub_sub_cancel_right, ← inner_sub_right]
      exact real_inner_le_norm _ _)
  rw [integral_const, probReal_univ, one_smul, sq (exp _), ← exp_add,
    show ‖θ‖ ^ 2 / (2 * t) + ‖θ‖ ^ 2 / (2 * t) = ‖θ‖ ^ 2 / t by field_simp; ring] at h
  have h1 : 1 ≤ ∫ x, exp (-(⟪θ, x⟫ - m)) ∂ν := by
    have hle : (∫ x, (-(⟪θ, x⟫ - m) + 1) ∂ν) ≤ ∫ x, exp (-(⟪θ, x⟫ - m)) ∂ν :=
      integral_mono (hi (by fun_prop)) (hi (by fun_prop)) fun x => add_one_le_exp _
    rw [integral_add (hi (by fun_prop)) (integrable_const _), integral_neg,
      integral_sub (hi (by fun_prop)) (integrable_const _), integral_const, integral_const,
      probReal_univ, one_smul, one_smul, sub_self, neg_zero, zero_add] at hle
    exact hle
  exact (le_mul_of_one_le_right (integral_nonneg fun _ => (exp_pos _).le) h1).trans h

/-! ### Exponential tails -/

private def ramp (r : ℝ) : ℝ := max 0 (min 1 r)

private lemma continuous_ramp : Continuous ramp := by unfold ramp; fun_prop

private lemma ramp_nonneg (r : ℝ) : 0 ≤ ramp r := le_max_left _ _

private lemma ramp_le_one (r : ℝ) : ramp r ≤ 1 := max_le zero_le_one (min_le_left _ _)

private lemma ramp_of_nonpos {r : ℝ} (h : r ≤ 0) : ramp r = 0 := by
  rw [ramp, max_eq_left ((min_le_right _ _).trans h)]

private lemma ramp_of_one_le {r : ℝ} (h : 1 ≤ r) : ramp r = 1 := by
  rw [ramp, min_eq_left h, max_eq_right zero_le_one]

/-- `ramp (y - r) ≤ y² / r²` for `r > 0`. -/
private lemma ramp_le_sq_div {y r : ℝ} (hr : 0 < r) : ramp (y - r) ≤ y ^ 2 / r ^ 2 := by
  rcases le_total y r with h | h
  · rw [ramp_of_nonpos (sub_nonpos.mpr h)]
    positivity
  · refine (ramp_le_one _).trans ?_
    rw [one_le_div (by positivity)]
    exact pow_le_pow_left₀ hr.le h 2

/-- Doubling of the tail of a function `Y` with `Y x ≤ 2 Y ((x + y) / 2) + Y y` and second moment at
most `1`. -/
private lemma tail_doubling (hν : MidpointBound ν 0)
    (hi : ∀ {f : E → ℝ}, Continuous f → Integrable f ν) {Y : E → ℝ} (hY : Continuous Y)
    (hm : ∀ x y, Y x ≤ 2 * Y ((1 / 2 : ℝ) • (x + y)) + Y y) (h2 : (∫ x, Y x ^ 2 ∂ν) ≤ 1) (r : ℝ) :
    3 / 4 * (∫ x, ramp (Y x - (2 * r + 5)) ∂ν) ≤ (∫ x, ramp (Y x - r) ∂ν) ^ 2 := by
  have hc (s : ℝ) : Continuous fun x => ramp (Y x - s) :=
    continuous_ramp.comp (hY.sub continuous_const)
  have h := hν (fun x => ramp (Y x - (2 * r + 5))) (fun x => 1 - ramp (Y x - 2))
    (fun x => ramp (Y x - r)) (hc _) (continuous_const.sub (hc _)) (hc _)
    (fun _ => ramp_nonneg _) (fun _ => sub_nonneg.mpr (ramp_le_one _)) (fun _ => ramp_nonneg _)
    (hi (hc _)) (hi (continuous_const.sub (hc _))) (hi (hc _)) (fun x y => by
      rw [zero_mul, zero_div, exp_zero, mul_one]
      rcases le_total (Y x) (2 * r + 5) with hx | hx
      · rw [ramp_of_nonpos (sub_nonpos.mpr hx), zero_mul]
        exact sq_nonneg _
      rcases le_total 3 (Y y) with hy | hy
      · rw [ramp_of_one_le (by linarith : 1 ≤ Y y - 2), sub_self, mul_zero]
        exact sq_nonneg _
      rw [ramp_of_one_le (by linarith [hm x y] : 1 ≤ Y ((1 / 2 : ℝ) • (x + y)) - r), one_pow]
      exact (mul_le_of_le_one_left (sub_nonneg.mpr (ramp_le_one _)) (ramp_le_one _)).trans
        (sub_le_self _ (ramp_nonneg _)))
  have hG : 3 / 4 ≤ ∫ x, (1 - ramp (Y x - 2)) ∂ν := by
    have hle : (∫ x, (1 - (1 / 4) * Y x ^ 2) ∂ν) ≤ ∫ x, (1 - ramp (Y x - 2)) ∂ν := by
      refine integral_mono (hi (by fun_prop)) (hi (continuous_const.sub (hc _))) fun x => ?_
      have := ramp_le_sq_div (y := Y x) (r := 2) two_pos
      simp only
      linarith
    rw [integral_sub (integrable_const _) ((hi (by fun_prop)).const_mul _), integral_const,
      probReal_univ, one_smul, integral_const_mul] at hle
    linarith
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left hG (integral_nonneg fun _ => ramp_nonneg _)).trans h

/-- The tail at `8 * 2 ^ k - 5` is at most `3/4 * (4/27) ^ (2 ^ k)`. -/
private lemma tail_le (hν : MidpointBound ν 0)
    (hi : ∀ {f : E → ℝ}, Continuous f → Integrable f ν) {Y : E → ℝ} (hY : Continuous Y)
    (hm : ∀ x y, Y x ≤ 2 * Y ((1 / 2 : ℝ) • (x + y)) + Y y) (h2 : (∫ x, Y x ^ 2 ∂ν) ≤ 1) (k : ℕ) :
    (∫ x, ramp (Y x - (8 * 2 ^ k - 5)) ∂ν) ≤ 3 / 4 * (4 / 27) ^ (2 ^ k) := by
  induction k with
  | zero =>
    have hle : (∫ x, ramp (Y x - 3) ∂ν) ≤ ∫ x, (1 / 9) * Y x ^ 2 ∂ν := by
      refine integral_mono (hi ?_) (hi (by fun_prop)) fun x => ?_
      · exact continuous_ramp.comp (by fun_prop)
      · have := ramp_le_sq_div (y := Y x) (r := 3) three_pos
        simp only
        linarith
    rw [integral_const_mul] at hle
    norm_num at hle ⊢
    linarith
  | succ k ih =>
    have h := tail_doubling hν hi hY hm h2 (8 * 2 ^ k - 5)
    rw [show 2 * (8 * 2 ^ k - 5) + 5 = 8 * 2 ^ (k + 1) - (5 : ℝ) by ring] at h
    have h0 : 0 ≤ ∫ x, ramp (Y x - (8 * 2 ^ k - 5)) ∂ν := integral_nonneg fun _ => ramp_nonneg _
    have h3 := h.trans (pow_le_pow_left₀ h0 ih 2)
    have e : (3 / 4 * (4 / 27 : ℝ) ^ (2 ^ k)) ^ 2 = 3 / 4 * (3 / 4 * (4 / 27) ^ (2 ^ (k + 1))) := by
      rw [mul_pow, ← pow_mul, ← pow_succ]
      ring
    rw [e] at h3
    exact le_of_mul_le_mul_left h3 (by norm_num)

private lemma exp_le_sum_ramp (y : ℝ) (K : ℕ) (hy : y ≤ 8 * 2 ^ K - 4) :
    exp (y / 16) ≤ exp (1 / 4) +
      ∑ k ∈ Finset.range K, exp (2 ^ k) * ramp (y - (8 * 2 ^ k - 5)) := by
  induction K with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, add_zero, exp_le_exp]
    norm_num at hy
    linarith
  | succ K ih =>
    rw [Finset.sum_range_succ, ← add_assoc]
    rcases le_total y (8 * 2 ^ K - 4) with h | h
    · exact (ih h).trans (le_add_of_nonneg_right (mul_nonneg (exp_pos _).le (ramp_nonneg _)))
    · rw [ramp_of_one_le (by linarith), mul_one]
      have h1 : exp (y / 16) ≤ exp (2 ^ K) := by
        rw [exp_le_exp]
        rw [pow_succ] at hy
        linarith
      have h2 : 0 ≤ ∑ k ∈ Finset.range K, exp (2 ^ k) * ramp (y - (8 * 2 ^ k - 5)) :=
        Finset.sum_nonneg fun _ _ => mul_nonneg (exp_pos _).le (ramp_nonneg _)
      linarith [exp_pos (1 / 4 : ℝ)]

private lemma sum_geometric_double_le (K : ℕ) :
    ∑ k ∈ Finset.range K, exp (2 ^ k) * (3 / 4 * (4 / 27 : ℝ) ^ (2 ^ k)) ≤ 3 / 5 := by
  have hr : exp 1 * (4 / 27) ≤ 41 / 100 := by nlinarith [exp_one_lt_d9]
  have h0 : 0 ≤ exp 1 * (4 / 27) := by positivity
  have hterm (k : ℕ) : exp (2 ^ k) * (3 / 4 * (4 / 27 : ℝ) ^ (2 ^ k)) ≤
      3 / 4 * (41 / 100) ^ (k + 1) := by
    have e : exp (2 ^ k) * (3 / 4 * (4 / 27 : ℝ) ^ (2 ^ k)) =
        3 / 4 * (exp 1 * (4 / 27)) ^ (2 ^ k) := by
      rw [mul_pow, ← exp_nat_mul]
      push_cast
      ring_nf
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine (pow_le_pow_left₀ h0 hr _).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_)
    exact Nat.lt_two_pow_self
  refine (Finset.sum_le_sum fun k _ => hterm k).trans ?_
  have hs : ∀ K : ℕ, ∑ k ∈ Finset.range K, 3 / 4 * (41 / 100 : ℝ) ^ (k + 1) =
      3 / 4 * (41 / 59) * (1 - (41 / 100) ^ K) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih => rw [Finset.sum_range_succ, ih]; ring
  rw [hs]
  have : (0 : ℝ) ≤ (41 / 100) ^ K := by positivity
  linarith

/-- **Exponential integrability.** Let `ν` be a probability measure with bounded support that
satisfies the midpoint integral inequality with parameter `0`, and let `Y` be a continuous function
with `Y x ≤ 2 Y ((x + y) / 2) + Y y` and second moment at most `1`. Then the integral of
`exp (Y / 16)` is at most `2`. -/
private theorem MidpointBound.integral_exp_div_le (hν : MidpointBound ν 0)
    (hi : ∀ {f : E → ℝ}, Continuous f → Integrable f ν) {R : ℝ}
    (hs : ∀ᵐ x ∂ν, x ∈ Metric.closedBall 0 R) {Y : E → ℝ} (hY : Continuous Y)
    (hm : ∀ x y, Y x ≤ 2 * Y ((1 / 2 : ℝ) • (x + y)) + Y y) (h2 : (∫ x, Y x ^ 2 ∂ν) ≤ 1) :
    (∫ x, exp (Y x / 16) ∂ν) ≤ 2 := by
  obtain ⟨G, hG⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn hY.continuousOn
  obtain ⟨K, hK⟩ : ∃ K : ℕ, G ≤ 8 * 2 ^ K - 4 := by
    obtain ⟨K, hK⟩ := exists_nat_ge ((G + 4) / 8)
    refine ⟨K, ?_⟩
    have h1 : (K : ℝ) ≤ 2 ^ K := by exact_mod_cast Nat.lt_two_pow_self.le
    linarith
  have hc (s : ℝ) : Continuous fun x => ramp (Y x - s) := continuous_ramp.comp (by fun_prop)
  have hsi : Integrable (fun x => ∑ k ∈ Finset.range K,
      exp (2 ^ k) * ramp (Y x - (8 * 2 ^ k - 5))) ν :=
    integrable_finsetSum _ fun k _ => (hi (hc _)).const_mul _
  have hle : (∫ x, exp (Y x / 16) ∂ν) ≤ ∫ x, (exp (1 / 4) +
      ∑ k ∈ Finset.range K, exp (2 ^ k) * ramp (Y x - (8 * 2 ^ k - 5))) ∂ν := by
    refine integral_mono_ae (hi (by fun_prop)) ((integrable_const _).add hsi) ?_
    filter_upwards [hs] with x hx
    exact exp_le_sum_ramp _ K (((le_abs_self _).trans (hG x hx)).trans hK)
  rw [integral_add (integrable_const _) hsi, integral_const, probReal_univ, one_smul,
    integral_finsetSum _ fun k _ => (hi (hc _)).const_mul _] at hle
  simp_rw [integral_const_mul] at hle
  have h3 := (Finset.sum_le_sum fun k (_ : k ∈ Finset.range K) =>
    mul_le_mul_of_nonneg_left (tail_le hν hi hY hm h2 k) (exp_pos ((2 : ℝ) ^ k)).le).trans
    (sum_geometric_double_le K)
  have h4 : exp (1 / 4) ≤ 7 / 5 := by
    have h5 := exp_bound_div_one_sub_of_interval (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
    norm_num at h5
    linarith
  linarith

/-- **Exponential integrability of affine functions.** Let `ν` be a probability measure with
bounded support that satisfies the midpoint integral inequality with parameter `0`, and let `X`
be an affine function with second moment at most `1`. Then the integral of `exp (|X| / 16)` is
at most `2`. -/
theorem MidpointBound.integral_exp_abs_inner_le (hν : MidpointBound ν 0)
    (hi : ∀ {f : E → ℝ}, Continuous f → Integrable f ν) {R : ℝ}
    (hs : ∀ᵐ x ∂ν, x ∈ Metric.closedBall 0 R) (θ : E) (b : ℝ)
    (h2 : (∫ x, (⟪θ, x⟫ - b) ^ 2 ∂ν) ≤ 1) :
    (∫ x, exp (|⟪θ, x⟫ - b| / 16) ∂ν) ≤ 2 := by
  refine hν.integral_exp_div_le hi hs (Y := fun x => |⟪θ, x⟫ - b|) (by fun_prop) (fun x y => ?_)
    (by simpa only [sq_abs] using h2)
  have e : ⟪θ, x⟫ - b = 2 * (⟪θ, (1 / 2 : ℝ) • (x + y)⟫ - b) - (⟪θ, y⟫ - b) := by
    rw [real_inner_smul_right, inner_add_right]
    ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_two]

/-- **Eighth moments of affine maps.** Let `ν` be a probability measure with bounded support that
satisfies the midpoint integral inequality with parameter `0`, and let `L` be a continuous map with
`L x = 2 L ((x + y) / 2) - L y`. Then the eighth moment of the norm of `L` is at most `4 * 10 ^ 14`
times the fourth power of its second moment. -/
theorem MidpointBound.integral_norm_pow_eight_le (hν : MidpointBound ν 0)
    (hi : ∀ {f : E → ℝ}, Continuous f → Integrable f ν) {R : ℝ}
    (hs : ∀ᵐ x ∂ν, x ∈ Metric.closedBall 0 R) {L : E → E} (hL : Continuous L)
    (hm : ∀ x y, L x = (2 : ℝ) • L ((1 / 2 : ℝ) • (x + y)) - L y) :
    (∫ x, ‖L x‖ ^ 8 ∂ν) ≤ 4 * 10 ^ 14 * (∫ x, ‖L x‖ ^ 2 ∂ν) ^ 4 := by
  set I := ∫ x, ‖L x‖ ^ 2 ∂ν
  have hI : 0 ≤ I := integral_nonneg fun _ => sq_nonneg _
  rcases hI.eq_or_lt with h | h
  · have hz := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg ‖L x‖) (hi (by fun_prop))).mp
      h.symm
    have he : (fun x => ‖L x‖ ^ 8) =ᵐ[ν] fun _ => 0 := by
      filter_upwards [hz] with x hx
      have hx0 : ‖L x‖ = 0 := by simpa using hx
      rw [hx0, zero_pow (by norm_num)]
    rw [integral_congr_ae he, integral_zero]
    positivity
  have hr : 0 < √I := sqrt_pos.mpr h
  have hr2 : √I ^ 2 = I := sq_sqrt hI
  have h1 := hν.integral_exp_div_le hi hs (Y := fun x => ‖L x‖ / √I) (by fun_prop) (fun x y => by
    rw [← mul_div_assoc, ← add_div]
    gcongr
    rw [hm x y]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg zero_le_two]) (by
    simp_rw [div_pow]
    rw [integral_div, hr2, div_self h.ne'])
  have hpt (x : E) : ‖L x‖ ^ 8 ≤ (16 * √I) ^ 8 * 40320 * exp (‖L x‖ / √I / 16) := by
    have h3 := pow_div_factorial_le_exp (x := ‖L x‖ / √I / 16) (by positivity) 8
    rw [div_le_iff₀ (by positivity), show ((Nat.factorial 8 : ℕ) : ℝ) = 40320 by
      norm_num [Nat.factorial]] at h3
    calc ‖L x‖ ^ 8 = (16 * √I) ^ 8 * (‖L x‖ / √I / 16) ^ 8 := by field_simp
      _ ≤ (16 * √I) ^ 8 * (exp (‖L x‖ / √I / 16) * 40320) := by gcongr
      _ = _ := by ring
  calc (∫ x, ‖L x‖ ^ 8 ∂ν) ≤ ∫ x, (16 * √I) ^ 8 * 40320 * exp (‖L x‖ / √I / 16) ∂ν :=
        integral_mono (hi (by fun_prop)) (hi (by fun_prop)) hpt
    _ = (16 * √I) ^ 8 * 40320 * ∫ x, exp (‖L x‖ / √I / 16) ∂ν := integral_const_mul _ _
    _ ≤ (16 * √I) ^ 8 * 40320 * 2 := by gcongr
    _ = 16 ^ 8 * 40320 * 2 * (√I ^ 2) ^ 4 := by ring
    _ ≤ 4 * 10 ^ 14 * I ^ 4 := by
        rw [hr2]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end MathlibExt.Probability.ThinShell
