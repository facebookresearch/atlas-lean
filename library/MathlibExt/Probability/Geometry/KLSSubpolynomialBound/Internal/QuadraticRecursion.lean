/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Geometry.KLSSubpolynomialBound.Internal.QuadraticForms
import MathlibExt.Probability.Geometry.KLSSubpolynomialBound.Internal.Calculus
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A recursion for the variance of quadratic forms

A constant in the variance inequality for quadratic forms, valid for all log-concave measures
with bounded support in a given dimension, can be improved by running the localization first on a
short time interval, where the constant itself controls the covariance, and then on a longer one,
where the Gaussian factor does.
-/

open MeasureTheory Real Set Filter Topology Finset Matrix
open scoped ENNReal RealInnerProductSpace

@[expose] public noncomputable section
namespace MathlibExt.Probability.ThinShell.Localization

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- `KB n K` says that, for every `a > 0`, every probability measure on `ℝⁿ` with a log-concave
density, bounded support and covariance at most `a` satisfies the variance inequality for quadratic
forms, centred at its barycentre, with constant `K a`. -/
def KB (n : ℕ) (K : ℝ) : Prop :=
  ∀ (μ : Measure (EuclideanSpace ℝ (Fin n))) (R : ℝ) (p : EuclideanSpace ℝ (Fin n) → ℝ) (a : ℝ)
    (b : EuclideanSpace ℝ (Fin n)), IsProbabilityMeasure μ →
    (∀ᵐ x ∂μ, x ∈ Metric.closedBall 0 R) → IsLogConcaveDensity p →
    μ = volume.withDensity (fun x => ENNReal.ofReal (p x)) → 0 < a →
    (∀ θ, ⟪θ, b⟫ = ∫ y, ⟪θ, y⟫ ∂μ) →
    (∀ θ, (∫ x, (⟪θ, x⟫ - ∫ y, ⟪θ, y⟫ ∂μ) ^ 2 ∂μ) ≤ a * ‖θ‖ ^ 2) → QuadBound μ b (K * a)

variable {μ : Measure (EuclideanSpace ℝ (Fin n))} {R : ℝ} {p : EuclideanSpace ℝ (Fin n) → ℝ}

/-- The Gaussian tilt at `(0, 0)` of a probability measure is the measure itself: the expectation of
`f` under it is the integral of `f`. -/
lemma ev_zero [IsProbabilityMeasure μ] (f : E → ℝ) : ev μ f 0 0 = ∫ x, f x ∂μ := by
  have h : shellTilt (0 : E) 0 = 0 := by ext; simp [shellTilt]
  rw [ev, h, tilted_zero]

private lemma tilted_shellTilt_zero [IsProbabilityMeasure μ] : μ.tilted (shellTilt 0 0) = μ := by
  have h : shellTilt (0 : E) 0 = 0 := by ext; simp [shellTilt]
  rw [h, tilted_zero]

/-- The variance inequality for quadratic forms under the tilted measure at a positive time. -/
private lemma quadBound_time [IsFiniteMeasure μ] [NeZero μ]
    (ha : ∀ᵐ x ∂μ, x ∈ Metric.closedBall 0 R)
    (hmid : ∀ (c : EuclideanSpace ℝ (Fin n)) (t : ℝ), MidpointBound (μ.tilted (shellTilt c t)) t)
    (c : E) {t : ℝ} (ht : 0 < t) :
    QuadBound (μ.tilted (shellTilt c t)) (bary μ c t) (4 / t) := by
  intro B hB
  have h := time_mul_cv_qf_le ha hmid hB (bary μ c t) c ht
  rw [div_mul_eq_mul_div, le_div_iff₀' ht]
  refine le_trans (le_of_eq ?_) h
  simp only [cv, ev, sq]

/-- Suppose that `KB n K` holds, and let `μ` be a nonzero finite measure on `ℝⁿ` with a log-concave
density and bounded support. If the trace of the `q`-th power of the covariance matrix of its
Gaussian tilt at `(c, t)` is at most `s ^ q`, where `t ≥ 0`, `q ≠ 0` and `s > 0`, then this tilt
satisfies the variance inequality for quadratic forms, centred at its barycentre, with constant
`K s`. -/
lemma quadBound_tilted [IsFiniteMeasure μ] [NeZero μ] (ha : ∀ᵐ x ∂μ, x ∈ Metric.closedBall 0 R)
    (hp : IsLogConcaveDensity p) (hd : μ = volume.withDensity (fun x => ENNReal.ofReal (p x)))
    {K : ℝ} (hK : KB n K) (c : E) {t : ℝ} (ht : 0 ≤ t) {q : ℕ} (hq : q ≠ 0) {s : ℝ} (hs : 0 < s)
    (h : tr μ q c t ≤ s ^ q) :
    QuadBound (μ.tilted (shellTilt c t)) (bary μ c t) (K * s) := by
  obtain ⟨p', hp', hd'⟩ := exists_density_tilted hp hd c ht
  exact hK _ R p' s (bary μ c t) (tilted_prob ha c t) (tilted_ae ha c t) hp' hd' hs
    (inner_bary ha c t) (variance_le_of_trace ha c t hq hs.le h)

section Phases

variable [IsFiniteMeasure μ] [NeZero μ] (ha : ∀ᵐ x ∂μ, x ∈ Metric.closedBall 0 R)
include ha

/-- The longer time interval: the Gaussian factor controls the growth of the trace. -/
private lemma phase_two
    (hmid : ∀ (c : EuclideanSpace ℝ (Fin n)) (t : ℝ), MidpointBound (μ.tilted (shellTilt c t)) t)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm) (b : E) {q : ℕ} (hq : 3 ≤ q)
    {A t₀ ρ l : ℝ} (hA : 0 < A) (ht₀0 : 0 < t₀) (hρ : 1 < ρ) (hl0 : 0 < l)
    (hA1 : A * ρ ^ (2 * q - 1) * t₀ ≤ 1) (c : E) :
    cv μ (fun x => qf B (x - b)) (fun x => qf B (x - b)) c t₀ ≤
      exp 1 * (4 / (ρ * t₀) * ev μ (fun x => ‖mvec B (x - b)‖ ^ 2) c t₀ +
        (l * ev μ (fun x => qf B (x - b) ^ 4) c t₀ + 1 / A ^ q * tr μ q c t₀ / l) / 2) := by
  set f : E → ℝ := fun x => qf B (x - b) with hf_def
  set h : E → ℝ := fun x => ‖mvec B (x - b)‖ ^ 2 with hh_def
  have hf : Continuous f := (continuous_qf B).comp (by fun_prop)
  have hh : Continuous h := ((continuous_mvec B).comp (by fun_prop)).norm.pow 2
  have hh0 (x : E) (s : ℝ) : 0 ≤ ev μ h x s := integral_nonneg fun _ => sq_nonneg _
  have hρ0 : 0 < ρ := by linarith
  set T := ρ * t₀ with hT
  have ht₀T : t₀ < T := by rw [hT]; nlinarith
  have hT0 : 0 < T := ht₀0.trans ht₀T
  set N : ℝ := A ^ q with hN
  have hN0 : 0 < N := by positivity
  set m : ℕ := 2 * q * (q - 1) with hm
  have hmR : (m : ℝ) = 2 * q * (q - 1) := by
    rw [hm, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)]
    norm_num
  let ω (s : ℝ) := (t₀ / max s (t₀ / 2)) ^ m / N
  have hmx (s : ℝ) : 0 < max s (t₀ / 2) := (half_pos ht₀0).trans_le (le_max_right _ _)
  have hω (s : ℝ) (hs : t₀ ≤ s) : ω s = (t₀ / s) ^ m / N := by
    unfold ω
    rw [max_eq_left (by linarith)]
  have hstep := localization_step ha hf (t₁ := t₀) (t₂ := T) (σ := A * ρ ^ (2 * (q - 1)))
    ht₀T (by positivity) ?_ (q := q) (by omega) (ω := ω) (ω' := fun s => -(m / s) * ω s)
    (r := fun s => m / s) ?_ ?_ ?_ ?_ ?_ ?_ (H := fun x s => 4 / T * ev μ h x s) ?_ ?_ ?_ ?_ ?_
    hl0 c
  · rw [hω t₀ le_rfl, div_self ht₀0.ne', one_pow] at hstep
    exact hstep
  · have h1 : A * ρ ^ (2 * (q - 1)) * T = A * ρ ^ (2 * q - 1) * t₀ := by
      rw [show 2 * q - 1 = 2 * (q - 1) + 1 by omega, pow_succ, hT]
      ring
    have h2 : A * ρ ^ (2 * (q - 1)) * (T - t₀) ≤ A * ρ ^ (2 * (q - 1)) * T :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact h2.trans (h1 ▸ hA1)
  · exact ((continuous_const.div (by fun_prop) fun s => (hmx s).ne').pow m).div_const N
  · intro s _
    have := hmx s
    change 0 < (t₀ / max s (t₀ / 2)) ^ m / N
    positivity
  · intro s hs
    have hs0 : 0 < s := ht₀0.trans_le hs.1
    have hd : HasDerivAt (fun s => (t₀ / s) ^ m / N) (-(m / s) * ((t₀ / s) ^ m / N)) s := by
      refine ((((hasDerivAt_const s t₀).div (hasDerivAt_id' s) hs0.ne').pow m).div_const
        N).congr_deriv ?_
      obtain ⟨r, hr⟩ : ∃ r, m = r + 1 := ⟨m - 1, by
        have : 1 ≤ m := by rw [hm]; exact Nat.mul_pos (by omega) (by omega)
        omega⟩
      rw [hr, Nat.add_sub_cancel]
      simp only [Pi.div_apply, pow_succ]
      field_simp
      ring
    have h2 := hd.congr_of_eventuallyEq (f₁ := ω) (by
      filter_upwards [lt_mem_nhds (show t₀ / 2 < s by linarith [hs.1])] with r hr
      unfold ω
      rw [max_eq_left hr.le])
    rwa [← hω s hs.1] at h2
  · intro s hs
    have hs0 : 0 < s := ht₀0.trans_le hs.1
    rw [hω s hs.1]
    have h9 : (A * ρ ^ (2 * (q - 1))) ^ q = N * ρ ^ m := by
      rw [mul_pow A (ρ ^ (2 * (q - 1))) q, ← pow_mul,
        show 2 * (q - 1) * q = m by rw [hm]; ring]
    have e : (t₀ / s) ^ m / N * (A * ρ ^ (2 * (q - 1))) ^ q = (T / s) ^ m := by
      rw [h9, hT, show ρ * t₀ / s = t₀ / s * ρ by ring, mul_pow]
      field_simp
    rw [e]
    exact one_le_pow₀ (by rw [one_le_div hs0]; exact hs.2)
  · intro s _
    simp only [neg_mul, le_refl]
  · intro x s hs _
    have hs0 : 0 < s := ht₀0.trans_le hs.1
    have h1 := op_trace_covM_pow_le ha x s (by positivity) (quadBound_time ha hmid x hs0) hq
    refine h1.trans (le_of_eq ?_)
    change (q : ℝ) * (q - 1) / 2 * (4 / s * tr μ q x s) = m / s * tr μ q x s
    rw [hmR]
    ring
  · exact continuous_const.mul (ev_cont ha hh)
  · exact fun x s _ => mul_nonneg (by positivity) (hh0 x s)
  · exact fun x s _ => (ev_regular ha hh x s).const_mul _
  · intro x s _ _
    rw [(ev_regular ha hh x s).op_const_mul, ev_op ha hh, mul_zero]
  · intro x
    have h1 := time_mul_cv_qf_le ha hmid hB b x hT0
    rw [div_mul_eq_mul_div, le_div_iff₀' hT0]
    exact h1

/-- The short time interval: the constant itself controls the growth of the traces. -/
private lemma phase_one (hp : IsLogConcaveDensity p)
    (hd : μ = volume.withDensity (fun x => ENNReal.ofReal (p x))) {K : ℝ} (hK1 : 1 ≤ K)
    (hK : KB n K) {f h : E → ℝ} (hf : Continuous f) (hh : Continuous h) (hh0' : ∀ x, 0 ≤ h x)
    {Q q : ℕ} (hq : 3 ≤ q) (hQ3 : 9 ≤ Q) {D₁ a t₀ N l β : ℝ} (hD₁0 : 0 < D₁) (hQ : D₁ ≤ exp Q)
    (ha0 : 0 < a) (ht₀ : t₀ = 1 / (4 * Q * K * a)) (hN0 : 0 < N) (hl0 : 0 < l) (hβ : 0 ≤ β)
    (hend : ∀ x, cv μ f f x t₀ ≤ exp 1 * (β * ev μ h x t₀ +
      (l * ev μ (fun x => f x ^ 4) x t₀ + 1 / N * tr μ q x t₀ / l) / 2)) :
    cv μ f f 0 0 ≤ exp 1 * (exp 1 * (β * ev μ h 0 0 + (l * ev μ (fun x => f x ^ 4) 0 0 +
      exp (q * (q - 1) / Q) / N * tr μ q 0 0 / l) / 2) +
      (l * ev μ (fun x => f x ^ 4) 0 0 + 1 / (D₁ * a ^ Q) * tr μ Q 0 0 / l) / 2) := by
  have hf4 : Continuous fun x => f x ^ 4 := by fun_prop
  have he : (0 : ℝ) < exp 1 := exp_pos 1
  have hh0 (x : E) (s : ℝ) : 0 ≤ ev μ h x s := integral_nonneg fun _ => hh0' _
  have hf40 (x : E) (s : ℝ) : 0 ≤ ev μ (fun x => f x ^ 4) x s :=
    integral_nonneg fun x => by positivity
  have hQ0 : (9 : ℝ) ≤ Q := by exact_mod_cast hQ3
  have hK0 : 0 < K := by linarith
  have ht₀0 : 0 < t₀ := by rw [ht₀]; positivity
  set r₁ : ℝ := Q * (Q - 1) / 2 * (K * (8 * a)) with hr₁
  set r₂ : ℝ := q * (q - 1) / 2 * (K * (8 * a)) with hr₂
  let w (s : ℝ) := exp (r₂ * (t₀ - s)) / N
  have hwd (s : ℝ) : HasDerivAt w (-r₂ * w s) s := by
    unfold w
    refine ((((hasDerivAt_id' s).const_sub t₀).const_mul r₂).exp.div_const N).congr_deriv ?_
    ring
  have hw0 (s : ℝ) : 0 < w s := by unfold w; positivity
  let ω₁ (s : ℝ) := exp (-r₁ * s) / (D₁ * a ^ Q)
  have hω₁d (s : ℝ) : HasDerivAt ω₁ (-r₁ * ω₁ s) s := by
    unfold ω₁
    refine (((hasDerivAt_id' s).const_mul (-r₁)).exp.div_const (D₁ * a ^ Q)).congr_deriv ?_
    ring
  have hω₁0 (s : ℝ) : 0 < ω₁ s := by unfold ω₁; positivity
  let H (x : E) (s : ℝ) := exp 1 * (β * ev μ h x s +
    (l * ev μ (fun x => f x ^ 4) x s + w s * tr μ q x s / l) / 2)
  have eH : H = fun x s => exp 1 * (β * ev μ h x s + 1 / 2 *
      (l * ev μ (fun x => f x ^ 4) x s + 1 / l * (w s * tr μ q x s))) := by
    funext x s
    simp only [H]
    ring
  have hr₁t : r₁ * t₀ = Q - 1 := by
    rw [hr₁, ht₀]
    field_simp
    ring
  have hω₁σ (s : ℝ) (hs : s ≤ t₀) : 1 ≤ ω₁ s * (8 * a) ^ Q := by
    have h1 : D₁ * exp (r₁ * s) ≤ 8 ^ Q := by
      have hr₁0 : 0 ≤ r₁ := by
        have : 0 ≤ (Q : ℝ) - 1 := by linarith
        rw [hr₁]
        positivity
      have h2 : exp (r₁ * s) ≤ exp Q := by
        rw [exp_le_exp]
        have := mul_le_mul_of_nonneg_left hs hr₁0
        linarith
      have h3 : exp Q * exp Q ≤ (8 : ℝ) ^ Q := by
        have h4 : exp Q = exp 1 ^ Q := by rw [← exp_nat_mul, mul_one]
        rw [h4, ← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ Q
        nlinarith [exp_one_lt_d9, exp_pos 1]
      exact (mul_le_mul hQ h2 (exp_pos _).le (exp_pos _).le).trans h3
    change 1 ≤ exp (-r₁ * s) / (D₁ * a ^ Q) * (8 * a) ^ Q
    rw [neg_mul, exp_neg, mul_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul,
      ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rwa [inv_mul_eq_div, le_div_iff₀ (exp_pos _)]
  have phase₁ := localization_step ha hf (t₁ := 0) (t₂ := t₀) (σ := 8 * a) ht₀0 (by positivity)
    ?_ (q := Q) (by omega) (ω := ω₁) (ω' := fun s => -r₁ * ω₁ s) (r := fun _ => r₁) ?_ ?_ ?_ ?_ ?_
    ?_ (H := H) ?_ ?_ ?_ ?_ ?_ hl0 0
  · have h1 : ω₁ 0 = 1 / (D₁ * a ^ Q) := by unfold ω₁; rw [mul_zero, exp_zero]
    have h2 : w 0 = exp (q * (q - 1) / Q) / N := by
      unfold w
      congr 2
      rw [hr₂, ht₀, sub_zero]
      field_simp
      ring
    rw [h1] at phase₁
    refine phase₁.trans (le_of_eq ?_)
    simp only [H, h2]
  · rw [sub_zero, ht₀, mul_one_div, div_le_one (by positivity)]
    have h1 : 9 ≤ Q * K := by nlinarith
    nlinarith
  · unfold ω₁; fun_prop
  · exact fun s _ => hω₁0 s
  · exact fun s _ => hω₁d s
  · exact fun s hs => hω₁σ s hs.2
  · intro s _
    simp only [neg_mul, le_refl]
  · intro x s hs hlt
    have hcov8 : tr μ Q x s ≤ (8 * a) ^ Q :=
      le_of_mul_le_mul_left (hlt.le.trans (hω₁σ s hs.2.le)) (hω₁0 s)
    have h1 : op (drift μ x s) x s (tr μ Q) ≤ (Q : ℝ) * (Q - 1) / 2 * (K * (8 * a) * tr μ Q x s) :=
      op_trace_covM_pow_le ha x s (by positivity)
        (quadBound_tilted ha hp hd hK x hs.1 (by omega) (by positivity) hcov8) (by omega)
    refine h1.trans (le_of_eq ?_)
    rw [hr₁]
    ring
  · have hwc : Continuous w := by unfold w; fun_prop
    exact continuous_const.mul ((continuous_const.mul (ev_cont ha hh)).add
      (((continuous_const.mul (ev_cont ha hf4)).add
        (((hwc.comp continuous_snd).mul (tr_cont ha q)).div_const l)).div_const 2))
  · intro x s _
    have h1 := hh0 x s
    have h2 := hf40 x s
    have h3 := tr_nonneg ha q x s
    have h4 := hw0 s
    change 0 ≤ exp 1 * (β * ev μ h x s +
      (l * ev μ (fun x => f x ^ 4) x s + w s * tr μ q x s / l) / 2)
    positivity
  · intro x s _
    have h1 := (ev_regular ha hh x s).const_mul β
    have h2 := (ev_regular ha hf4 x s).const_mul l
    have h3 := ((regular_timeFn x (hwd s).differentiableAt).mul (tr_regular ha q x s)).const_mul
      (1 / l)
    rw [eH]
    exact (h1.add ((h2.add h3).const_mul (1 / 2))).const_mul (exp 1)
  · intro x s hs hlt
    have h1 := (ev_regular ha hh x s).const_mul β
    have h2 := (ev_regular ha hf4 x s).const_mul l
    have h3 := (regular_timeFn x (hwd s).differentiableAt).mul (tr_regular ha q x s)
    have h3' := h3.const_mul (1 / l)
    rw [eH, (h1.add ((h2.add h3').const_mul (1 / 2))).op_const_mul,
      h1.op_add ((h2.add h3').const_mul (1 / 2)), (ev_regular ha hh x s).op_const_mul,
      ev_op ha hh, mul_zero, zero_add, (h2.add h3').op_const_mul, h2.op_add h3',
      (ev_regular ha hf4 x s).op_const_mul, ev_op ha hf4, mul_zero, zero_add, h3.op_const_mul,
      (tr_regular ha q x s).op_time_mul _ (hwd s).differentiableAt, (hwd s).deriv]
    have hcov8 : tr μ Q x s ≤ (8 * a) ^ Q :=
      le_of_mul_le_mul_left (hlt.le.trans (hω₁σ s hs.2.le)) (hω₁0 s)
    have h4 := op_trace_covM_pow_le ha x s (by positivity)
      (quadBound_tilted ha hp hd hK x hs.1 (by omega) (by positivity) hcov8) hq
    change op (drift μ x s) x s (tr μ q) ≤ (q : ℝ) * (q - 1) / 2 * (K * (8 * a) * tr μ q x s) at h4
    have h5 : -r₂ * w s * tr μ q x s + w s * op (drift μ x s) x s (tr μ q) ≤ 0 := by
      have h6 := mul_le_mul_of_nonneg_left h4 (hw0 s).le
      rw [hr₂]
      linarith
    refine mul_nonpos_of_nonneg_of_nonpos he.le (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) h5))
  · intro x
    have h1 := hend x
    change _ ≤ exp 1 * (β * ev μ h x t₀ +
      (l * ev μ (fun x => f x ^ 4) x t₀ + w t₀ * tr μ q x t₀ / l) / 2)
    have h2 : w t₀ = 1 / N := by unfold w; rw [sub_self, mul_zero, exp_zero]
    rwa [h2]

end Phases

/-- The fourth moment of a quadratic form, in terms of the covariance bound. -/
private lemma fourth_moment_le [IsProbabilityMeasure μ] (hmid : MidpointBound μ 0)
    (hi : ∀ {f : E → ℝ}, Continuous f → Integrable f μ)
    (ha : ∀ᵐ x ∂μ, x ∈ Metric.closedBall 0 R) {a : ℝ} {b : E}
    (hb : ∀ θ, ⟪θ, b⟫ = ∫ y, ⟪θ, y⟫ ∂μ)
    (hcov : ∀ θ, (∫ x, (⟪θ, x⟫ - ∫ y, ⟪θ, y⟫ ∂μ) ^ 2 ∂μ) ≤ a * ‖θ‖ ^ 2)
    (B : Matrix (Fin n) (Fin n) ℝ) :
    (∫ x, qf B (x - b) ^ 4 ∂μ) ≤
      4 * 10 ^ 14 * (n * a * ∫ x, ‖mvec B (x - b)‖ ^ 2 ∂μ) ^ 2 := by
  have hI : (∫ x, ‖x - b‖ ^ 2 ∂μ) ≤ n * a := by
    simp_rw [EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply]
    rw [integral_finsetSum _ fun i _ => hi (by fun_prop)]
    refine (sum_le_sum (g := fun _ => a) fun i _ => ?_).trans (by simp)
    have h1 := hcov (EuclideanSpace.single i 1)
    have hns : ‖(EuclideanSpace.single i (1 : ℝ) : E)‖ = 1 := by
      rw [EuclideanSpace.single, PiLp.norm_single, norm_one]
    have e (x : E) : ⟪(EuclideanSpace.single i (1 : ℝ) : E), x⟫ = x i := by
      rw [EuclideanSpace.inner_single_left, map_one, one_mul]
    have h2 := hb (EuclideanSpace.single i 1)
    rw [← h2] at h1
    simp only [e, hns, one_pow, mul_one] at h1
    exact h1
  have hI0 : 0 ≤ ∫ x, ‖x - b‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hg₀0 : 0 ≤ ∫ x, ‖mvec B (x - b)‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  refine (integral_qf_four_le hmid hi ha B b).trans ?_
  gcongr

/-- The variance is at most `0` when the fourth moment is. -/
private lemma variance_eq_zero_of_fourth [IsProbabilityMeasure μ]
    (hi : ∀ {f : E → ℝ}, Continuous f → Integrable f μ) {f : E → ℝ} (hf : Continuous f)
    (h1 : (∫ x, f x ^ 4 ∂μ) ≤ 0) : (∫ x, f x ^ 2 ∂μ) - (∫ x, f x ∂μ) ^ 2 ≤ 0 := by
  have h2 := sq_integral_mul_le hi (f := fun x => f x ^ 2) (g := fun _ => 1) (by fun_prop)
    continuous_const
  simp only [mul_one, one_pow, integral_const, probReal_univ, one_smul] at h2
  have h3 : (∫ x, (f x ^ 2) ^ 2 ∂μ) = ∫ x, f x ^ 4 ∂μ := by simp_rw [← pow_mul]
  rw [h3] at h2
  have h4 : (∫ x, f x ^ 2 ∂μ) = 0 := pow_eq_zero_iff two_ne_zero |>.mp
    (le_antisymm (h2.trans h1) (sq_nonneg _))
  rw [h4, zero_sub, neg_nonpos]
  exact sq_nonneg _

/-- The numerical constants of the recursion. -/
private lemma final_bound {V x y A₁ A₂ A₃ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h₁ : A₁ ≤ y) (h₂ : A₂ ≤ y)
    (h₃ : A₃ ≤ y) (h : V ≤ exp 1 * (exp 1 * (16 * x + (A₁ + A₂) / 2) + (A₁ + A₃) / 2)) :
    V ≤ 119 * x + 11 * y := by
  have he : (0 : ℝ) < exp 1 := exp_pos 1
  have h1 : V ≤ exp 1 * (exp 1 * (16 * x + y) + y) := by
    refine h.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ (by linarith)) he.le)
    exact mul_le_mul_of_nonneg_left (by linarith) he.le
  have h3 : exp 1 * exp 1 ≤ 119 / 16 := by nlinarith [exp_one_lt_d9, exp_pos 1]
  have h6 := mul_le_mul_of_nonneg_right h3 hx
  have h7 := mul_le_mul_of_nonneg_right h3 hy
  have h8 := mul_le_mul_of_nonneg_right (show exp 1 ≤ 3 by linarith [exp_one_lt_d9]) hy
  have e : exp 1 * (exp 1 * (16 * x + y) + y) =
      16 * (exp 1 * exp 1 * x) + exp 1 * exp 1 * y + exp 1 * y := by ring
  linarith

/-- For a probability measure on `ℝⁿ` with bounded support and covariance at most `a`, the trace of
the `r`-th power of its covariance matrix is at most `n * a ^ r`. -/
lemma tr_zero_le [IsProbabilityMeasure μ] (ha : ∀ᵐ x ∂μ, x ∈ Metric.closedBall 0 R) {a : ℝ}
    (hcov : ∀ θ, (∫ x, (⟪θ, x⟫ - ∫ y, ⟪θ, y⟫ ∂μ) ^ 2 ∂μ) ≤ a * ‖θ‖ ^ 2) (r : ℕ) :
    tr μ r 0 0 ≤ n * a ^ r := by
  have : NeZero μ := ⟨IsProbabilityMeasure.ne_zero μ⟩
  refine trace_pow_le_of_forall (covM_posSemidef ha 0 0) (fun θ => ?_) r
  have h1 := sum_covM_eq_variance ha 0 0 (WithLp.toLp 2 θ)
  have h2 := hcov (WithLp.toLp 2 θ)
  rw [tilted_shellTilt_zero] at h1
  rw [EuclideanSpace.real_norm_sq_eq] at h2
  exact h1.trans_le h2

/-- The initial values of the weighted traces. -/
private lemma initial_trace [IsProbabilityMeasure μ] (ha : ∀ᵐ x ∂μ, x ∈ Metric.closedBall 0 R)
    {a : ℝ} (ha0 : 0 < a)
    (hcov : ∀ θ, (∫ x, (⟪θ, x⟫ - ∫ y, ⟪θ, y⟫ ∂μ) ^ 2 ∂μ) ≤ a * ‖θ‖ ^ 2) {W D l y D₁ : ℝ}
    (hW : 0 ≤ W) (hD : 0 < D) (hl : 0 < l) (hln : (n : ℝ) / l = D₁ * y) (r : ℕ)
    (hWD : W * D₁ ≤ D) (hy : 0 ≤ y) :
    W / (D * a ^ r) * tr μ r 0 0 / l ≤ y := by
  have htr := tr_zero_le ha hcov r
  have har : 0 < a ^ r := pow_pos ha0 r
  calc W / (D * a ^ r) * tr μ r 0 0 / l ≤ W / (D * a ^ r) * (n * a ^ r) / l := by gcongr
    _ = W / D * (n / l) := by field_simp
    _ = W * D₁ / D * y := by rw [hln]; ring
    _ ≤ 1 * y := by
        gcongr
        rw [div_le_one hD]
        exact hWD
    _ = y := one_mul _

/-- **Improvement of the constant for quadratic forms.** If the variance inequality for quadratic
forms holds in dimension `n` with constant `K ≥ 1`, then it also holds with constant
`119 Q K / ρ + 11`, for every choice of parameters that satisfies the conditions below. -/
private theorem KB.improve (hn : 0 < n) {K : ℝ} (hK1 : 1 ≤ K) (hK : KB n K) {Q q : ℕ} (hq : 3 ≤ q)
    (hqQ : q ^ 2 ≤ Q) (hQ : 4 * 10 ^ 14 * (n : ℝ) ^ 3 ≤ exp Q) {D ρ : ℝ} (hD : 1 ≤ D)
    (hDq : 3 * (4 * 10 ^ 14 * (n : ℝ) ^ 3) ≤ D ^ q) (hρ : 1 < ρ)
    (hρK : D * ρ ^ (2 * q - 1) ≤ 4 * Q * K) : KB n (119 * Q * K / ρ + 11) := by
  intro μ R p a b hμ ha hp hd ha0 hb hcov B hB
  have : NeZero μ := ⟨hμ.ne_zero⟩
  have hmid (c : E) (t : ℝ) : MidpointBound (μ.tilted (shellTilt c t)) t :=
    hp.midpointBound_tilted hd c t
  have hi {g : E → ℝ} (hg : Continuous g) : Integrable g μ := int_cont ha hg
  set f : E → ℝ := fun x => qf B (x - b) with hf_def
  set h : E → ℝ := fun x => ‖mvec B (x - b)‖ ^ 2 with hh_def
  have hf : Continuous f := (continuous_qf B).comp (by fun_prop)
  have hh : Continuous h := ((continuous_mvec B).comp (by fun_prop)).norm.pow 2
  set g₀ := ∫ x, h x ∂μ with hg₀
  have hg₀0 : 0 ≤ g₀ := integral_nonneg fun _ => sq_nonneg _
  change (∫ x, f x ^ 2 ∂μ) - (∫ x, f x ∂μ) ^ 2 ≤ (119 * Q * K / ρ + 11) * a * g₀
  have hmid0 : MidpointBound μ 0 := by
    have := hmid 0 0
    rwa [tilted_shellTilt_zero] at this
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hG4 : (∫ x, f x ^ 4 ∂μ) ≤ 4 * 10 ^ 14 * (n * a * g₀) ^ 2 :=
    fourth_moment_le hmid0 hi ha hb hcov B
  rcases hg₀0.eq_or_lt with hz | hg₀p
  · rw [← hz, mul_zero]
    rw [← hz] at hG4
    exact variance_eq_zero_of_fourth hi hf (by simpa using hG4)
  have hQ3 : 9 ≤ Q := le_trans (by nlinarith) hqQ
  have hQ0 : (9 : ℝ) ≤ Q := by exact_mod_cast hQ3
  have hK0 : 0 < K := by linarith
  set D₁ : ℝ := 4 * 10 ^ 14 * (n : ℝ) ^ 3 with hD₁
  have hD₁0 : 0 < D₁ := by positivity
  set t₀ := 1 / (4 * Q * K * a) with ht₀
  have ht₀0 : 0 < t₀ := by positivity
  have hρ0 : 0 < ρ := by linarith
  set l := 1 / (4 * 10 ^ 14 * n ^ 2 * a * g₀) with hl
  have hl0 : 0 < l := by positivity
  have hDa : 0 < D * a := by positivity
  have hA1 : D * a * ρ ^ (2 * q - 1) * t₀ ≤ 1 := by
    have e : D * a * ρ ^ (2 * q - 1) * t₀ = D * ρ ^ (2 * q - 1) / (4 * Q * K) := by
      rw [ht₀]
      field_simp
    rw [e, div_le_one (by positivity)]
    exact hρK
  have phase₁ := phase_one ha hp hd hK1 hK hf hh (fun _ => sq_nonneg _) hq hQ3 hD₁0 hQ ha0 ht₀
    (N := (D * a) ^ q) (by positivity) hl0 (β := 4 / (ρ * t₀)) (by positivity)
    (phase_two ha hmid hB b hq hDa ht₀0 hρ hl0 hA1)
  rw [ev_zero h, ev_zero fun x => f x ^ 4, mul_pow D a q] at phase₁
  have hln : (n : ℝ) / l = D₁ * (a * g₀) := by
    rw [hl, hD₁]
    field_simp
  have hy : 0 ≤ a * g₀ := by positivity
  have hlG : l * ∫ x, f x ^ 4 ∂μ ≤ a * g₀ := by
    refine (mul_le_mul_of_nonneg_left hG4 hl0.le).trans (le_of_eq ?_)
    rw [hl]
    field_simp
  have h₁ := initial_trace ha ha0 hcov zero_le_one hD₁0 hl0 hln Q (by rw [one_mul]) hy
  have h₂ := initial_trace ha ha0 hcov (W := exp (q * (q - 1) / Q)) (exp_pos _).le
    (D := D ^ q) (by positivity) hl0 hln q (by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hD₁0.le) hDq
      have h1 : (q : ℝ) * (q - 1) / Q ≤ 1 := by
        rw [div_le_one (by linarith)]
        have h3 : (q : ℝ) ^ 2 ≤ Q := by exact_mod_cast hqQ
        have h4 : (3 : ℝ) ≤ q := by exact_mod_cast hq
        nlinarith
      exact (exp_le_exp.mpr h1).trans (by linarith [exp_one_lt_d9])) hy
  have hV : (∫ x, f x ^ 2 ∂μ) - (∫ x, f x ∂μ) ^ 2 = cv μ f f 0 0 := by
    rw [cv, ev_zero, ev_zero]
    simp only [sq]
  have h4 : 4 / (ρ * t₀) * g₀ = 16 * (Q * K / ρ * a * g₀) := by
    rw [ht₀]
    field_simp
    ring
  change cv μ f f 0 0 ≤ exp 1 * (exp 1 * (4 / (ρ * t₀) * g₀ + _) + _) at phase₁
  rw [h4] at phase₁
  rw [hV]
  refine (final_bound (by positivity) hy hlG h₂ h₁ phase₁).trans (le_of_eq ?_)
  ring

/-! ### Solving the recursion -/

private lemma KB.mono {K K' : ℝ} (h : K ≤ K') (hK : KB n K) : KB n K' := by
  intro μ R p a b hμ ha hp hd ha0 hb hcov B hB
  refine (hK μ R p a b hμ ha hp hd ha0 hb hcov B hB).trans ?_
  have h1 : 0 ≤ ∫ x, ‖mvec B (x - b)‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  gcongr

/-- A finite constant for quadratic forms, from the comparison of moments. -/
private lemma KB.start : KB n (2 * 10 ^ 7 * n + 1) := by
  intro μ R p a b hμ ha hp hd ha0 hb hcov B hB
  have : NeZero μ := ⟨hμ.ne_zero⟩
  have hi {g : E → ℝ} (hg : Continuous g) : Integrable g μ := int_cont ha hg
  have hmid0 : MidpointBound μ 0 := by
    have := hp.midpointBound_tilted hd 0 0
    rwa [tilted_shellTilt_zero] at this
  have hf : Continuous fun x => qf B (x - b) := (continuous_qf B).comp (by fun_prop)
  have hG4 := fourth_moment_le hmid0 hi ha hb hcov B
  set g₀ := ∫ x, ‖mvec B (x - b)‖ ^ 2 ∂μ
  have hg0 : 0 ≤ g₀ := integral_nonneg fun _ => sq_nonneg _
  have h2 := sq_integral_mul_le hi (f := fun x => qf B (x - b) ^ 2) (g := fun _ => 1)
    (by fun_prop) continuous_const
  simp only [mul_one, one_pow, integral_const, probReal_univ, one_smul] at h2
  have h3 : (∫ x, (qf B (x - b) ^ 2) ^ 2 ∂μ) = ∫ x, qf B (x - b) ^ 4 ∂μ := by simp_rw [← pow_mul]
  rw [h3] at h2
  have h4 : (∫ x, qf B (x - b) ^ 2 ∂μ) ≤ 2 * 10 ^ 7 * (n * a * g₀) := by
    refine abs_le_of_sq_le_sq ((h2.trans hG4).trans (le_of_eq (by ring))) (by positivity)
      |>.trans' (le_abs_self _)
  have h5 : 0 ≤ a * g₀ := by positivity
  have h6 := sq_nonneg (∫ x, qf B (x - b) ∂μ)
  linarith

/-- **An explicit constant for quadratic forms.** Let `n ≥ 1`, let `q ≥ 3` and `Q ≥ q ^ 2` be
natural numbers with `4 * 10 ^ 14 * n ^ 3 ≤ e ^ Q`, and let `D ≥ 1` be a real number with
`3 * (4 * 10 ^ 14 * n ^ 3) ≤ D ^ q`. Then `KB n K` holds with `K = 44 + D * (476 * Q) ^ (2 * q)`. -/
theorem KB.solve (hn : 0 < n) {Q q : ℕ} (hq : 3 ≤ q)
    (hqQ : q ^ 2 ≤ Q) (hQ : 4 * 10 ^ 14 * (n : ℝ) ^ 3 ≤ exp Q) {D : ℝ} (hD : 1 ≤ D)
    (hDq : 3 * (4 * 10 ^ 14 * (n : ℝ) ^ 3) ≤ D ^ q) :
    KB n (44 + D * (476 * Q) ^ (2 * q)) := by
  have hQ3 : 9 ≤ Q := le_trans (by nlinarith) hqQ
  have hQ0 : (9 : ℝ) ≤ Q := by exact_mod_cast hQ3
  set M : ℝ := 44 + D * (476 * Q) ^ (2 * q) with hM
  have hp0 : 0 ≤ D * (476 * Q) ^ (2 * q) := by positivity
  -- one step: from `K ≥ M` to `max (K / 2) M`
  have step (K : ℝ) (hK : KB n K) (hKM : M ≤ K) : KB n (max (K / 2) M) := by
    have hρK : D * (476 * (Q : ℝ)) ^ (2 * q - 1) ≤ 4 * Q * K := by
      have h1 : (476 * (Q : ℝ)) ^ (2 * q - 1) ≤ (476 * Q) ^ (2 * q) :=
        pow_le_pow_right₀ (by linarith) (by omega)
      have h2 : D * (476 * (Q : ℝ)) ^ (2 * q - 1) ≤ D * (476 * Q) ^ (2 * q) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      have h3 : K ≤ 4 * Q * K := le_mul_of_one_le_left (by linarith) (by linarith)
      linarith
    have h := KB.improve hn (by linarith) hK hq hqQ hQ hD hDq (ρ := 476 * Q) (by linarith) hρK
    refine h.mono ?_
    have e : 119 * Q * K / (476 * Q) = K / 4 := by
      field_simp
      ring
    rw [e]
    refine le_trans ?_ (le_max_left _ _)
    linarith
  -- iterate
  have iter (m : ℕ) : KB n (max ((2 * 10 ^ 7 * n + 1 + M) / 2 ^ m) M) := by
    induction m with
    | zero => exact KB.start.mono (le_max_of_le_left (by rw [pow_zero, div_one]; linarith))
    | succ m ih =>
      refine (step _ ih (le_max_right _ _)).mono ?_
      refine max_le ?_ (le_max_right _ _)
      rw [pow_succ (2 : ℝ) m, ← div_div]
      rcases le_total ((2 * 10 ^ 7 * n + 1 + M) / 2 ^ m) M with h | h
      · rw [max_eq_right h]
        exact le_max_of_le_right (by linarith)
      · rw [max_eq_left h]
        exact le_max_left _ _
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ((2 * 10 ^ 7 * n + 1 + M) / M) (one_lt_two (α := ℝ))
  have h := iter m
  rwa [max_eq_right] at h
  rw [div_le_iff₀ (by positivity)]
  rw [div_lt_iff₀ (by linarith)] at hm
  linarith

end MathlibExt.Probability.ThinShell.Localization
