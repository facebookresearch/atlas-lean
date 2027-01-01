/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Geometry.ThinShellFlow
import MathlibExt.Probability.Geometry.KLSSubpolynomialBound.Internal.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Gradient of localized expectations

For a finite measure `μ` with bounded support, the gradient in the tilt of an expectation is
a covariance. This file records its evolution, and shows that the time times its norm is a
subsolution, which gives the bound of the gradient by the localized expectation of the slope.
-/

open MeasureTheory Real Set Filter Topology Finset
open scoped ENNReal RealInnerProductSpace

@[expose] public noncomputable section
namespace MathlibExt.Probability.ThinShell.Localization

variable {n : ℕ} {c : EuclideanSpace ℝ (Fin n)} {t : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-! ### Regularized norms of families of fields -/

variable {ι : Type*} [Fintype ι] {W : ι → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}

private lemma hasDerivAt_sqrt_add {δ : ℝ} (hδ : 0 < δ) {y : ℝ} (hy : y ∈ Ici (0 : ℝ)) :
    HasDerivAt (fun y => √(y + δ ^ 2)) (1 / (2 * √(y + δ ^ 2))) y := by
  have hy' : 0 ≤ y := hy
  exact ((hasDerivAt_id' y).add_const (δ ^ 2)).sqrt (by positivity)

private lemma hasDerivAt_sqrt_add' {δ : ℝ} (hδ : 0 < δ) {y : ℝ} (hy : y ∈ Ici (0 : ℝ)) :
    HasDerivAt (fun y => 1 / (2 * √(y + δ ^ 2))) (-(1 / (4 * √(y + δ ^ 2) ^ 3))) y := by
  have hy' : 0 ≤ y := hy
  have hs : 0 < √(y + δ ^ 2) := sqrt_pos.mpr (by positivity)
  refine ((hasDerivAt_const y (1 : ℝ)).div ((hasDerivAt_sqrt_add hδ hy).const_mul 2)
    (by positivity)).congr_deriv ?_
  field_simp
  ring

private lemma regular_sum_sq (h : ∀ i, Regular c t (W i)) :
    Regular c t (fun x s => ∑ i, W i x s ^ 2) := by
  simp_rw [sq]
  exact Regular.sum (U := fun i x s => W i x s * W i x s) fun i => (h i).mul (h i)

private lemma op_sum_sq (h : ∀ i, Regular c t (W i)) (b : Fin n → ℝ) :
    op b c t (fun x s => ∑ i, W i x s ^ 2) =
      ∑ i, (2 * W i c t * op b c t (W i) + ∑ k, slopeAt c t (W i) k ^ 2) := by
  simp_rw [sq]
  rw [Regular.op_sum (U := fun i x s => W i x s * W i x s) fun i => (h i).mul (h i)]
  exact sum_congr rfl fun i _ => by rw [(h i).op_sq]; simp_rw [sq]

private lemma slope_sum_sq (h : ∀ i, Regular c t (W i)) (k : Fin n) :
    slopeAt c t (fun x s => ∑ i, W i x s ^ 2) k = 2 * ∑ i, W i c t * slopeAt c t (W i) k := by
  simp_rw [sq, slopeAt]
  have hd := (HasDerivAt.fun_sum (u := univ) (A := fun i s =>
    line (fun x r => W i x r * W i x r) c t k s) (fun i _ =>
      (((h i).mul (h i)).space k 0).hasDerivAt)).deriv
  change deriv (fun s => ∑ i, line (fun x r => W i x r * W i x r) c t k s) 0 = _
  rw [hd, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have := (h i).slope_mul (h i) k
  unfold slopeAt at this
  rw [this]
  ring

/-- The regularized Euclidean norm `√(∑ᵢ Wᵢ² + δ²)` of a family of functions `Wᵢ` on `ℝⁿ × ℝ`. -/
def rnorm (δ : ℝ) (W : ι → E → ℝ → ℝ) (x : E) (s : ℝ) : ℝ := √((∑ i, W i x s ^ 2) + δ ^ 2)

private lemma rnorm_regular {δ : ℝ} (hδ : 0 < δ) (h : ∀ i, Regular c t (W i)) :
    Regular c t (rnorm δ W) :=
  (regular_sum_sq h).comp (φ := fun y => √(y + δ ^ 2)) (S := Ici 0)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    (fun _ hy => hasDerivAt_sqrt_add hδ hy) (fun _ hy => hasDerivAt_sqrt_add' hδ hy)

/-- The regularized norm of a family of fields is a subsolution when the inner product of the
family with its image under the operator is nonnegative. -/
private lemma op_rnorm_nonneg {δ : ℝ} (hδ : 0 < δ) (h : ∀ i, Regular c t (W i)) (b : Fin n → ℝ)
    (hW : 0 ≤ ∑ i, W i c t * op b c t (W i)) : 0 ≤ op b c t (rnorm δ W) := by
  have hc := (regular_sum_sq h).op_comp (φ := fun y => √(y + δ ^ 2)) (S := Ici 0)
    (fun x s => sum_nonneg fun i _ => sq_nonneg _)
    (fun _ hy => hasDerivAt_sqrt_add hδ hy) (fun _ hy => hasDerivAt_sqrt_add' hδ hy) b
  change op b c t (rnorm δ W) = _ at hc
  rw [hc, op_sum_sq h]
  set q := ∑ i, W i c t ^ 2 with hq
  set N := √(q + δ ^ 2) with hN
  have hq0 : 0 ≤ q := sum_nonneg fun i _ => sq_nonneg _
  have hN0 : 0 < N := sqrt_pos.mpr (by positivity)
  have hN2 : N ^ 2 = q + δ ^ 2 := sq_sqrt (by positivity)
  set P := ∑ i, ∑ k, slopeAt c t (W i) k ^ 2 with hP
  have hS : (∑ k, slopeAt c t (fun x s => ∑ i, W i x s ^ 2) k ^ 2) ≤ 4 * q * P := by
    rw [hP, sum_comm, mul_sum]
    refine sum_le_sum fun k _ => ?_
    rw [slope_sum_sq h, mul_pow]
    have := sum_mul_sq_le_sq_mul_sq univ (fun i => W i c t) (fun i => slopeAt c t (W i) k)
    linarith
  have hP0 : 0 ≤ P := sum_nonneg fun i _ => sum_nonneg fun k _ => sq_nonneg _
  rw [sum_add_distrib, ← hP]
  have e1 : (∑ i, 2 * W i c t * op b c t (W i)) = 2 * ∑ i, W i c t * op b c t (W i) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [e1]
  have h1 : 0 ≤ 1 / (2 * N) * (2 * ∑ i, W i c t * op b c t (W i)) := by positivity
  have h2 : 1 / (4 * N ^ 3) / 2 * (∑ k, slopeAt c t (fun x s => ∑ i, W i x s ^ 2) k ^ 2) ≤
      1 / (2 * N) * P := by
    refine (mul_le_mul_of_nonneg_left hS (by positivity)).trans ?_
    have hqN : q ≤ N ^ 2 := by rw [hN2]; linarith [sq_nonneg δ]
    calc 1 / (4 * N ^ 3) / 2 * (4 * q * P) ≤ 1 / (4 * N ^ 3) / 2 * (4 * N ^ 2 * P) := by gcongr
      _ = 1 / (2 * N) * P := by field_simp
  rw [mul_add]
  have e3 : -(1 / (4 * N ^ 3)) / 2 * (∑ k, slopeAt c t (fun x s => ∑ i, W i x s ^ 2) k ^ 2) =
      -(1 / (4 * N ^ 3) / 2 * ∑ k, slopeAt c t (fun x s => ∑ i, W i x s ^ 2) k ^ 2) := by ring
  rw [e3]
  linarith

/-! ### Covariances of localized expectations -/

variable {μ : Measure (EuclideanSpace ℝ (Fin n))} {R : ℝ}
  {f g : EuclideanSpace ℝ (Fin n) → ℝ}

/-- The integral of `g f` minus the product of the integrals of `g` and `f`, all against
`μ.tilted (shellTilt c t)`. If `μ ≠ 0`, the weight `exp (⟪c, x⟫ - t ‖x‖² / 2)` is integrable for `μ`
and `g`, `f` and `g f` are integrable for the tilted measure, this is the covariance of `g` and `f`
under the Gaussian tilt of `μ` at `(c, t)`. -/
def cv (μ : Measure E) (g f : E → ℝ) (c : E) (t : ℝ) : ℝ :=
  ev μ (fun x => g x * f x) c t - ev μ g c t * ev μ f c t

variable [IsFiniteMeasure μ] [NeZero μ] (ha : ∀ᵐ x ∂μ, x ∈ Metric.closedBall 0 R)
include ha

/-- For a nonzero finite measure supported in a ball and continuous functions `g` and `f`, the
covariance of `g` and `f` under the Gaussian tilts is regular at every `(c, t)`. -/
lemma cv_regular (hg : Continuous g) (hf : Continuous f) (c : E) (t : ℝ) :
    Regular c t (cv μ g f) :=
  (ev_regular ha (hg.mul hf) c t).sub ((ev_regular ha hg c t).mul (ev_regular ha hf c t))

/-- For a nonzero finite measure supported in a ball and continuous functions `g` and `f`, the
covariance of `g` and `f` under the Gaussian tilts is a continuous function of `(c, t)`. -/
lemma cv_cont (hg : Continuous g) (hf : Continuous f) :
    Continuous (fun p : E × ℝ => cv μ g f p.1 p.2) :=
  (ev_cont ha (hg.mul hf)).sub ((ev_cont ha hg).mul (ev_cont ha hf))

/-- For a nonzero finite measure supported in a ball and a continuous function `f`, the `i`-th
partial derivative in `c` of the expectation of `f` under the Gaussian tilts is
`cv μ (fun x => x i) f`. -/
lemma ev_slope_cv (hf : Continuous f) (c : E) (t : ℝ) (i : Fin n) :
    slopeAt c t (ev μ f) i = cv μ (fun x => x i) f c t := by
  rw [ev_slope ha hf, cv, mul_comm (ev μ f c t)]
  rfl

/-- For a nonzero finite measure supported in a ball and continuous functions `g` and `f`, the image
of the covariance of `g` and `f` under the localization operator, with the barycentre of the tilt as
drift, is minus the sum over `k` of the products of the covariances of `xₖ` with `g` and with
`f`. -/
lemma op_cv (hg : Continuous g) (hf : Continuous f) (c : E) (t : ℝ) :
    op (drift μ c t) c t (cv μ g f) =
      -∑ k, cv μ (fun x => x k) g c t * cv μ (fun x => x k) f c t := by
  have h1 := ev_regular ha (hg.mul hf) c t
  have h2 := ev_regular ha hg c t
  have h3 := ev_regular ha hf c t
  change op _ c t (fun x s => ev μ (fun x => g x * f x) x s - ev μ g x s * ev μ f x s) = _
  rw [show (fun x s => ev μ (fun x => g x * f x) x s - ev μ g x s * ev μ f x s) =
    fun x s => ev μ (g * f) x s - (fun x s => ev μ g x s * ev μ f x s) x s from rfl,
    h1.op_sub (h2.mul h3), ev_op ha (hg.mul hf), h2.op_mul h3, ev_op ha hg, ev_op ha hf]
  simp_rw [ev_slope_cv ha hg, ev_slope_cv ha hf]
  ring

/-- A continuous function is integrable for every Gaussian tilt of a nonzero finite measure
supported in a ball. -/
lemma tilted_int (hf : Continuous f) (c : E) (t : ℝ) :
    Integrable f (μ.tilted (shellTilt c t)) := by
  have := tilted_prob ha c t
  exact int_cont (tilted_ae ha c t) hf

/-- If a nonzero finite measure is supported in a closed ball around the origin on which `|f| ≤ G`,
then the expectation of `f` under every Gaussian tilt is at most `G` in absolute value. -/
lemma ev_abs_le {G : ℝ} (hG : ∀ x ∈ Metric.closedBall (0 : E) R, |f x| ≤ G)
    (c : E) (t : ℝ) : |ev μ f c t| ≤ G := by
  have := tilted_prob ha c t
  have h : ∀ᵐ x ∂μ.tilted (shellTilt c t), ‖f x‖ ≤ G := by
    filter_upwards [tilted_ae ha c t] with x hx using hG x hx
  have h2 := norm_integral_le_of_norm_le_const h
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at h2
  exact h2

/-- For a nonzero finite measure supported in a ball and a continuous function `f`, the covariance
of `⟪θ, ·⟫` and `f` under a Gaussian tilt is the integral of `f` times the centred function
`⟪θ, ·⟫`. -/
lemma sum_mul_cv (hf : Continuous f) (c : E) (t : ℝ) (θ : E) :
    (∑ i, θ i * cv μ (fun x => x i) f c t) =
      ∫ x, f x * (⟪θ, x⟫ - ∫ y, ⟪θ, y⟫ ∂μ.tilted (shellTilt c t)) ∂μ.tilted (shellTilt c t) := by
  have := tilted_prob ha c t
  set ν := μ.tilted (shellTilt c t) with hν
  have hi {g : E → ℝ} (hg : Continuous g) : Integrable g ν := tilted_int ha hg c t
  have hin (x : E) : ⟪θ, x⟫ = ∑ i, θ i * x i := by
    rw [PiLp.inner_apply]
    exact sum_congr rfl fun i _ => by simp [mul_comm]
  have h1 : (∫ y, ⟪θ, y⟫ ∂ν) = ∑ i, θ i * ∫ y : E, y i ∂ν := by
    simp_rw [hin]
    rw [integral_finsetSum _ fun i _ => hi (by fun_prop)]
    exact sum_congr rfl fun i _ => integral_const_mul _ _
  have h2 : (∫ x, f x * ⟪θ, x⟫ ∂ν) = ∑ i, θ i * ∫ x : E, x i * f x ∂ν := by
    simp_rw [hin, mul_sum]
    rw [integral_finsetSum _ fun i _ => hi (by fun_prop)]
    refine sum_congr rfl fun i _ => ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => by simp only; ring)
  simp_rw [mul_sub]
  rw [integral_sub (hi (by fun_prop)) (hi (by fun_prop)), integral_mul_const, h1, h2, mul_sum,
    ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [cv, ev, ← hν]
  ring

/-- The vector with entries `∫ xᵢ f - (∫ xᵢ) (∫ f)`, the integrals being taken against
`μ.tilted (shellTilt c t)`. If `μ ≠ 0`, the weight `exp (⟪c, x⟫ - t ‖x‖² / 2)` is integrable for `μ`
and `f`, the coordinates and their products with `f` are integrable for the tilted measure, these
are the covariances of the coordinates with `f` under the Gaussian tilt of `μ` at `(c, t)`. By
`ev_slope_cv` the vector is the gradient in `c` of the expectation of `f`, if `f` is continuous and
`μ` is nonzero, finite and supported in a ball. -/
def grad (μ : Measure E) (f : E → ℝ) (c : E) (t : ℝ) : E :=
  WithLp.toLp 2 fun i => cv μ (fun x => x i) f c t

omit [IsFiniteMeasure μ] [NeZero μ] ha in
/-- The squared norm of `grad μ f c t` is the sum of the squares of the covariances of the
coordinates with `f`. -/
lemma norm_sq_grad (c : E) (t : ℝ) :
    ‖grad μ f c t‖ ^ 2 = ∑ i, cv μ (fun x => x i) f c t ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

/-- Let `μ` be a nonzero finite measure supported in a ball and `f` a continuous function. If, under
the Gaussian tilt at `(c, t)`, the integral of `f` times the centred function `⟪θ, ·⟫` is at most
`C ‖θ‖` for every `θ`, where `C ≥ 0`, then the norm of `grad μ f c t` is at most `C`. -/
lemma norm_grad_le (hf : Continuous f) (c : E) (t : ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ θ : E, (∫ x, f x * (⟪θ, x⟫ - ∫ y, ⟪θ, y⟫ ∂μ.tilted (shellTilt c t))
      ∂μ.tilted (shellTilt c t)) ≤ C * ‖θ‖) : ‖grad μ f c t‖ ≤ C := by
  have h1 := h (grad μ f c t)
  rw [← sum_mul_cv ha hf c t] at h1
  have h2 : (∑ i, grad μ f c t i * cv μ (fun x => x i) f c t) = ‖grad μ f c t‖ ^ 2 := by
    rw [norm_sq_grad]
    exact sum_congr rfl fun i _ => (sq _).symm
  rw [h2] at h1
  rcases (norm_nonneg (grad μ f c t)).eq_or_lt with h0 | h0
  · rw [← h0]; exact hC
  · nlinarith

/-- The quadratic form of the covariance matrix on the gradient is the variance of an affine
function. -/
private lemma sum_grad_cv (c : E) (t : ℝ) (θ : E) :
    (∑ i, θ i * ∑ k, cv μ (fun x => x k) (fun x => x i) c t * θ k) =
      ∫ x, (⟪θ, x⟫ - ∫ y, ⟪θ, y⟫ ∂μ.tilted (shellTilt c t)) ^ 2 ∂μ.tilted (shellTilt c t) := by
  have := tilted_prob ha c t
  set ν := μ.tilted (shellTilt c t) with hν
  have hi {g : E → ℝ} (hg : Continuous g) : Integrable g ν := tilted_int ha hg c t
  have hin (x : E) : ⟪θ, x⟫ = ∑ i, θ i * x i := by
    rw [PiLp.inner_apply]
    exact sum_congr rfl fun i _ => by simp [mul_comm]
  have h1 (i : Fin n) : (∑ k, cv μ (fun x => x k) (fun x => x i) c t * θ k) =
      ∫ x : E, x i * (⟪θ, x⟫ - ∫ y, ⟪θ, y⟫ ∂ν) ∂ν := by
    rw [← sum_mul_cv ha (f := fun x : E => x i) (by fun_prop) c t θ]
    exact sum_congr rfl fun k _ => mul_comm _ _
  simp_rw [h1, ← integral_const_mul]
  rw [← integral_finsetSum _ fun i _ => hi (by fun_prop)]
  set m := ∫ y, ⟪θ, y⟫ ∂ν with hm
  have e : (fun x : E => ∑ i, θ i * (x i * (⟪θ, x⟫ - m))) = fun x => (⟪θ, x⟫ - m) ^ 2 +
      m * (⟪θ, x⟫ - m) := by
    funext x
    have : (∑ i, θ i * (x i * (⟪θ, x⟫ - m))) = (∑ i, θ i * x i) * (⟪θ, x⟫ - m) := by
      rw [sum_mul]
      exact sum_congr rfl fun i _ => by ring
    rw [this, ← hin]
    ring
  rw [e, integral_add (hi (by fun_prop)) (hi (by fun_prop)), integral_const_mul,
    integral_sub (hi (by fun_prop)) (integrable_const _), integral_const, probReal_univ, one_smul,
    ← hm, sub_self, mul_zero, add_zero]

/-! ### The time times the gradient is a subsolution -/

/-- Let `μ` be a nonzero finite measure supported in a ball, `f` a continuous function, `t > 0` and
`δ > 0`. If the variance of `⟪θ, ·⟫` under the Gaussian tilt at `(c, t)` is at most `‖θ‖² / t` for
every `θ`, then the regularized norm `√(‖s • grad μ f x s‖² + δ²)`, as a function of `(x, s)`, is
regular at `(c, t)`, and its image under the localization operator, with the barycentre of the tilt
as drift, is nonnegative. -/
lemma op_rnorm_time_grad (hf : Continuous f) {δ : ℝ} (hδ : 0 < δ) (c : E) (ht : 0 < t)
    (hcov : ∀ θ : E, t * (∫ x, (⟪θ, x⟫ - ∫ y, ⟪θ, y⟫ ∂μ.tilted (shellTilt c t)) ^ 2
      ∂μ.tilted (shellTilt c t)) ≤ ‖θ‖ ^ 2) :
    let W : Fin n → E → ℝ → ℝ := fun i x s => s * cv μ (fun x => x i) f x s
    Regular c t (rnorm δ W) ∧ 0 ≤ op (drift μ c t) c t (rnorm δ W) := by
  intro W
  have hr (i : Fin n) := cv_regular ha (g := fun x : E => x i) (by fun_prop) hf c t
  have hW (i : Fin n) : Regular c t (W i) :=
    (regular_timeFn c differentiableAt_id).mul (hr i)
  refine ⟨rnorm_regular hδ hW, op_rnorm_nonneg hδ hW _ ?_⟩
  have hop (i : Fin n) : op (drift μ c t) c t (W i) = cv μ (fun x => x i) f c t -
      t * ∑ k, cv μ (fun x => x k) (fun x => x i) c t * cv μ (fun x => x k) f c t := by
    have h := (hr i).op_time_mul (drift μ c t) (f := id) differentiableAt_id
    rw [op_cv ha (by fun_prop) hf, deriv_id] at h
    refine h.trans ?_
    simp only [id]
    ring
  simp_rw [hop]
  have e : (∑ i, W i c t * (cv μ (fun x => x i) f c t -
      t * ∑ k, cv μ (fun x => x k) (fun x => x i) c t * cv μ (fun x => x k) f c t)) =
      t * (‖grad μ f c t‖ ^ 2 - t * ∑ i, grad μ f c t i *
        ∑ k, cv μ (fun x => x k) (fun x => x i) c t * grad μ f c t k) := by
    rw [norm_sq_grad, mul_sub, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    change t * cv μ (fun x => x i) f c t * _ = _ - t * (t * (cv μ (fun x => x i) f c t *
      ∑ k, cv μ (fun x => x k) (fun x => x i) c t * cv μ (fun x => x k) f c t))
    ring
  rw [e, sum_grad_cv ha]
  exact mul_nonneg ht.le (sub_nonneg.mpr (hcov _))

end MathlibExt.Probability.ThinShell.Localization
