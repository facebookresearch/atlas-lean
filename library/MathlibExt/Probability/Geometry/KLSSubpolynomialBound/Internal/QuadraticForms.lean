/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Geometry.KLSSubpolynomialBound.Internal.CovarianceTrace
import MathlibExt.Probability.Geometry.KLSSubpolynomialBound.Internal.Calculus
import MathlibExt.Probability.Geometry.KLSSubpolynomialBound.Internal.MidpointMoments
import MathlibExt.Probability.Geometry.KLSSubpolynomialBound.Internal.PowerTrace

/-!
# Quadratic forms under Gaussian tilts

Gaussian tilts of a log-concave density are log-concave, traces of powers control the covariance
matrix, and quadratic forms satisfy a variance bound at positive times and a fourth moment bound.
-/

open MeasureTheory Real Set Filter Topology Finset Matrix
open scoped ENNReal RealInnerProductSpace

@[expose] public noncomputable section
namespace MathlibExt.Probability.ThinShell.Localization

variable {n : ℕ} {c : EuclideanSpace ℝ (Fin n)} {t : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin n)

variable {μ : Measure (EuclideanSpace ℝ (Fin n))} {R : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}

/-! ### Tilts of log-concave densities -/

/-- The exponent of the tilt is concave at nonnegative times. -/
private lemma shellTilt_midpoint (c : E) (ht : 0 ≤ t) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (x y : E) :
    (1 - s) * shellTilt c t x + s * shellTilt c t y ≤ shellTilt c t ((1 - s) • x + s • y) := by
  have h : ‖(1 - s) • x + s • y‖ ^ 2 ≤ (1 - s) * ‖x‖ ^ 2 + s * ‖y‖ ^ 2 := by
    simp only [EuclideanSpace.real_norm_sq_eq, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    change ((1 - s) * x i + s * y i) ^ 2 ≤ (1 - s) * (x i) ^ 2 + s * (y i) ^ 2
    nlinarith [mul_nonneg (mul_nonneg hs0.le (sub_nonneg.mpr hs1.le)) (sq_nonneg (x i - y i))]
  unfold shellTilt
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  nlinarith [mul_le_mul_of_nonneg_left h ht]

/-- The Gaussian tilts at times `t ≥ 0` of a measure with a log-concave density have log-concave
densities. -/
lemma exists_density_tilted {p : E → ℝ} (hp : IsLogConcaveDensity p)
    (hd : μ = volume.withDensity (fun x => ENNReal.ofReal (p x))) (c : E) (ht : 0 ≤ t) :
    ∃ p' : E → ℝ, IsLogConcaveDensity p' ∧
      μ.tilted (shellTilt c t) = volume.withDensity (fun x => ENNReal.ofReal (p' x)) := by
  set Z := ∫ x, exp (shellTilt c t x) ∂μ with hZ
  have hZ0 : 0 ≤ Z := integral_nonneg fun _ => (exp_pos _).le
  have hcs : Continuous (shellTilt c t) := by unfold shellTilt; fun_prop
  refine ⟨fun x => p x * (exp (shellTilt c t x) / Z), ⟨?_, ?_, ?_⟩, ?_⟩
  · exact hp.1.mul ((continuous_exp.comp hcs).measurable.div_const Z)
  · exact fun x => mul_nonneg (hp.2.1 x) (div_nonneg (exp_pos _).le hZ0)
  · intro x y s hs0 hs1
    have h1 := hp.2.2 x y s hs0 hs1
    have hw (z : E) : 0 ≤ exp (shellTilt c t z) / Z := div_nonneg (exp_pos _).le hZ0
    have h2 : (exp (shellTilt c t x) / Z) ^ (1 - s) * (exp (shellTilt c t y) / Z) ^ s ≤
        exp (shellTilt c t ((1 - s) • x + s • y)) / Z := by
      rcases hZ0.eq_or_lt with h0 | h0
      · rw [← h0, div_zero, div_zero, div_zero, zero_rpow (sub_pos.mpr hs1).ne', zero_mul]
      rw [div_rpow (exp_pos _).le hZ0, div_rpow (exp_pos _).le hZ0, ← exp_mul, ← exp_mul,
        div_mul_div_comm, ← exp_add, ← rpow_add h0, sub_add_cancel, rpow_one]
      gcongr
      linarith [shellTilt_midpoint c ht hs0 hs1 x y]
    change (p x * (exp (shellTilt c t x) / Z)) ^ (1 - s) *
      (p y * (exp (shellTilt c t y) / Z)) ^ s ≤ _
    rw [mul_rpow (hp.2.1 x) (hw x), mul_rpow (hp.2.1 y) (hw y), mul_mul_mul_comm]
    exact mul_le_mul h1 h2 (mul_nonneg (rpow_nonneg (hw x) _) (rpow_nonneg (hw y) _)) (hp.2.1 _)
  · rw [Measure.tilted, ← hZ]
    nth_rw 1 [hd]
    have hm : Measurable fun x => ENNReal.ofReal (exp (shellTilt c t x) / Z) :=
      ((continuous_exp.comp hcs).measurable.div_const Z).ennreal_ofReal
    rw [← withDensity_mul _ hp.1.ennreal_ofReal hm]
    refine withDensity_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Pi.mul_apply]
    rw [ENNReal.ofReal_mul (hp.2.1 x)]

/-! ### The covariance and the trace of its powers -/

/-- A bound for the trace of the `q`-th power of a positive semidefinite matrix bounds its
quadratic form. -/
private lemma sum_mul_le_of_trace_pow_le {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) {q : ℕ}
    (hq : q ≠ 0) {s : ℝ} (hs : 0 ≤ s) (h : (A ^ q).trace ≤ s ^ q) (θ : Fin n → ℝ) :
    (∑ i, θ i * ∑ j, A i j * θ j) ≤ s * ∑ i, θ i ^ 2 := by
  obtain ⟨U, l, hU, hl, hp⟩ := exists_diag hA
  have hU' : Uᵀ * U = 1 := mul_eq_one_comm.mp hU
  have hT : (A ^ q).trace = ∑ p, l p ^ q := by
    have h1 := trace_pow_mul (hp q) 1
    rw [Matrix.mul_one, Matrix.mul_one, hU'] at h1
    rw [h1]
    exact sum_congr rfl fun p _ => by rw [Matrix.one_apply_eq, mul_one]
  have hls (p : Fin n) : l p ≤ s := by
    refine le_of_pow_le_pow_left₀ hq hs ?_
    refine le_trans ?_ (hT ▸ h)
    exact single_le_sum (f := fun p => l p ^ q) (fun p _ => pow_nonneg (hl p) q) (mem_univ p)
  have hA1 : A = U * diagonal l * Uᵀ := by simpa using hp 1
  have e1 : (∑ i, θ i * ∑ j, A i j * θ j) = ∑ p, l p * (∑ i, U i p * θ i) ^ 2 := by
    have h2 (i j : Fin n) : A i j = ∑ p, l p * (U i p * U j p) := by
      rw [hA1, Matrix.mul_apply]
      exact sum_congr rfl fun p _ => by rw [Matrix.mul_diagonal, transpose_apply]; ring
    simp_rw [h2, sum_mul, mul_sum, sq, sum_mul_sum, mul_sum]
    rw [sum_congr rfl fun i _ => sum_comm, sum_comm]
    exact sum_congr rfl fun p _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have e2 : (∑ i, θ i ^ 2) = ∑ p, (∑ i, U i p * θ i) ^ 2 := by
    have h3 (i j : Fin n) : (∑ p, U i p * U j p) = if i = j then 1 else 0 := by
      have := congrFun (congrFun hU i) j
      rw [Matrix.mul_apply, Matrix.one_apply] at this
      simpa [transpose_apply] using this
    have h4 : (∑ p, (∑ i, U i p * θ i) ^ 2) = ∑ i, ∑ j, θ i * θ j * ∑ p, U i p * U j p := by
      simp_rw [sq, sum_mul_sum, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun p _ => by ring
    rw [h4]
    refine sum_congr rfl fun i _ => ?_
    simp_rw [h3]
    simp [sq]
  rw [e1, e2, mul_sum]
  exact sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (hls p) (sq_nonneg _)

/-- If the quadratic form of a positive semidefinite `n × n` matrix `A` is at most `a` times the sum
of the squares of the coordinates, then the trace of `A ^ q` is at most `n * a ^ q`. -/
lemma trace_pow_le_of_forall {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) {a : ℝ}
    (h : ∀ θ : Fin n → ℝ, (∑ i, θ i * ∑ j, A i j * θ j) ≤ a * ∑ i, θ i ^ 2) (q : ℕ) :
    (A ^ q).trace ≤ n * a ^ q := by
  obtain ⟨U, l, hU, hl, hp⟩ := exists_diag hA
  have hU' : Uᵀ * U = 1 := mul_eq_one_comm.mp hU
  have hT : (A ^ q).trace = ∑ p, l p ^ q := by
    have h1 := trace_pow_mul (hp q) 1
    rw [Matrix.mul_one, Matrix.mul_one, hU'] at h1
    rw [h1]
    exact sum_congr rfl fun p _ => by rw [Matrix.one_apply_eq, mul_one]
  have hla (p : Fin n) : l p ≤ a := by
    have h1 := h fun i => U i p
    have h2 : (∑ i, U i p ^ 2) = 1 := by
      have := congrFun (congrFun hU' p) p
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
      simpa [transpose_apply, sq] using this
    have h3 : (∑ i, U i p * ∑ j, A i j * U j p) = l p := by
      have h4 : (Uᵀ * A * U) p p = l p := by
        have h5 := hp 1
        simp only [pow_one] at h5
        rw [h5, show Uᵀ * (U * diagonal l * Uᵀ) * U = (Uᵀ * U) * diagonal l * (Uᵀ * U) by
          simp only [Matrix.mul_assoc], hU', Matrix.one_mul, Matrix.mul_one,
          Matrix.diagonal_apply_eq]
      rw [← h4, Matrix.mul_assoc, Matrix.mul_apply]
      exact sum_congr rfl fun i _ => by rw [transpose_apply, Matrix.mul_apply]
    rwa [h2, mul_one, h3] at h1
  rw [hT]
  refine (sum_le_sum fun p _ => pow_le_pow_left₀ (hl p) (hla p) q).trans ?_
  simp

variable [IsFiniteMeasure μ] [NeZero μ] (ha : ∀ᵐ x ∂μ, x ∈ Metric.closedBall 0 R)
include ha

/-- For a nonzero finite measure supported in a ball, the quadratic form at `θ` of the covariance
matrix of a Gaussian tilt is the variance of `⟪θ, ·⟫` under the tilt. -/
lemma sum_covM_eq_variance (c : E) (t : ℝ) (θ : E) :
    (∑ i, θ i * ∑ j, covM μ c t i j * θ j) =
      ∫ x, (⟪θ, x⟫ - ∫ y, ⟪θ, y⟫ ∂μ.tilted (shellTilt c t)) ^ 2 ∂μ.tilted (shellTilt c t) := by
  rw [sum_covM ha, ← inner_bary ha]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [← inner_sub_right]
  rw [PiLp.inner_apply]
  congr 1
  exact sum_congr rfl fun i _ => by simp [mul_comm]

/-- Let `μ` be a nonzero finite measure supported in a ball. If the trace of the `q`-th power of the
covariance matrix of a Gaussian tilt is at most `s ^ q`, where `q ≠ 0` and `s ≥ 0`, then the
variance of `⟪θ, ·⟫` under the tilt is at most `s ‖θ‖²`. -/
lemma variance_le_of_trace (c : E) (t : ℝ) {q : ℕ} (hq : q ≠ 0) {s : ℝ} (hs : 0 ≤ s)
    (h : (covM μ c t ^ q).trace ≤ s ^ q) (θ : E) :
    (∫ x, (⟪θ, x⟫ - ∫ y, ⟪θ, y⟫ ∂μ.tilted (shellTilt c t)) ^ 2 ∂μ.tilted (shellTilt c t)) ≤
      s * ‖θ‖ ^ 2 := by
  rw [← sum_covM_eq_variance ha, EuclideanSpace.real_norm_sq_eq]
  exact sum_mul_le_of_trace_pow_le (covM_posSemidef ha c t) hq hs h θ

/-- The squared norm of the gradient of a localized expectation is at most the covariance bound
times the localized variance. -/
private lemma norm_sq_grad_le (hf : Continuous f) (c : E) (t : ℝ) {a : ℝ} (ha0 : 0 ≤ a)
    (hcov : ∀ θ : E, (∫ x, (⟪θ, x⟫ - ∫ y, ⟪θ, y⟫ ∂μ.tilted (shellTilt c t)) ^ 2
      ∂μ.tilted (shellTilt c t)) ≤ a * ‖θ‖ ^ 2) :
    ‖grad μ f c t‖ ^ 2 ≤ a * cv μ f f c t := by
  have := tilted_prob ha c t
  set ν := μ.tilted (shellTilt c t) with hν
  have hi {g : E → ℝ} (hg : Continuous g) : Integrable g ν := tilted_int ha hg c t
  set θ := grad μ f c t with hθ
  set M := ev μ f c t with hM
  set m := ∫ y, ⟪θ, y⟫ ∂ν with hm
  have h1 : ‖θ‖ ^ 2 = ∫ x, (f x - M) * (⟪θ, x⟫ - m) ∂ν := by
    have h2 := sum_mul_cv ha hf c t θ
    have h3 : (∑ i, θ i * cv μ (fun x => x i) f c t) = ‖θ‖ ^ 2 := by
      rw [hθ, norm_sq_grad]
      exact sum_congr rfl fun i _ => (sq _).symm
    rw [← h3, h2]
    simp_rw [sub_mul]
    rw [integral_sub (hi (by fun_prop)) (hi (by fun_prop)), integral_const_mul,
      integral_sub (hi (by fun_prop)) (integrable_const _), integral_const, probReal_univ,
      one_smul, ← hm, sub_self, mul_zero, sub_zero]
  have hV : (∫ x, (f x - M) ^ 2 ∂ν) = cv μ f f c t := by
    have e : (fun x => (f x - M) ^ 2) = fun x => f x * f x - 2 * M * f x + M ^ 2 := by
      funext x; ring
    rw [e, integral_add (hi (by fun_prop)) (integrable_const _), integral_sub (hi (by fun_prop))
      (hi (by fun_prop)), integral_const_mul, integral_const, probReal_univ, one_smul]
    change ev μ (fun x => f x * f x) c t - 2 * M * M + M ^ 2 = _
    rw [cv, ← hM]
    ring
  have h4 := sq_integral_mul_le hi (f := fun x => f x - M) (g := fun x => ⟪θ, x⟫ - m)
    (by fun_prop) (by fun_prop)
  rw [← h1, hV] at h4
  have hV0 : 0 ≤ cv μ f f c t := by rw [← hV]; exact integral_nonneg fun _ => sq_nonneg _
  have h5 := h4.trans (mul_le_mul_of_nonneg_left (hcov θ) hV0)
  rcases (sq_nonneg ‖θ‖).eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg ha0 hV0
  · nlinarith

/-! ### Quadratic forms -/

omit [IsFiniteMeasure μ] [NeZero μ] ha in
/-- The increment of a quadratic form, in terms of the image of the midpoint. -/
private lemma qf_sub_qf {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm) (b x y : E) :
    qf B (x - b) - qf B (y - b) = 2 * ⟪mvec B ((1 / 2 : ℝ) • (x + y) - b), x - y⟫ := by
  have h1 (u v : E) : (∑ i, ∑ j, B i j * (u i * v j)) = ∑ i, ∑ j, B i j * (v i * u j) := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      rw [show B j i = B i j from hB.apply i j]; ring
  have h2 := h1 (x - b) (y - b)
  have e1 : 2 * ⟪mvec B ((1 / 2 : ℝ) • (x + y) - b), x - y⟫ =
      ∑ i, ∑ j, B i j * (((x - b) i + (y - b) i) * ((x - b) j - (y - b) j)) := by
    rw [PiLp.inner_apply, mul_sum, sum_comm]
    refine sum_congr rfl fun i _ => ?_
    simp only [mvec, RCLike.inner_apply, conj_trivial, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    rw [show B j i = B i j from hB.apply i j]
    ring
  rw [e1]
  have e2 (i j : Fin n) : B i j * (((x - b) i + (y - b) i) * ((x - b) j - (y - b) j)) =
      B i j * ((x - b) i * (x - b) j) - B i j * ((y - b) i * (y - b) j) +
        (B i j * ((y - b) i * (x - b) j) - B i j * ((x - b) i * (y - b) j)) := by ring
  simp_rw [e2, sum_add_distrib, sum_sub_distrib]
  rw [h2, sub_self, add_zero]
  rfl

/-- Let `μ` be a nonzero finite measure supported in a ball, and suppose that its Gaussian tilt at
every `(c, t)` satisfies the midpoint integral inequality with parameter `t`. For `t > 0` and a
symmetric matrix `B`, the variance of `qf B (x - b)` under the tilt at `(c, t)`, multiplied by `t`,
is at most `4` times the expectation of `‖B (x - b)‖²`. -/
lemma time_mul_cv_qf_le
    (hmid : ∀ (c : EuclideanSpace ℝ (Fin n)) (t : ℝ), MidpointBound (μ.tilted (shellTilt c t)) t)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm) (b c : E) (ht : 0 < t) :
    t * cv μ (fun x => qf B (x - b)) (fun x => qf B (x - b)) c t ≤
      4 * ev μ (fun x => ‖mvec B (x - b)‖ ^ 2) c t := by
  have := tilted_prob ha c t
  have hq : Continuous fun x => qf B (x - b) := (continuous_qf B).comp (by fun_prop)
  have hm : Continuous fun x => mvec B (x - b) := (continuous_mvec B).comp (by fun_prop)
  have h := (hmid c t).mul_variance_le ht (fun hf => tilted_int ha hf c t) (tilted_ae ha c t)
    (u := fun x => qf B (x - b)) (g := fun x => 2 * ‖mvec B (x - b)‖) hq (by fun_prop)
    (fun x y => by
      rw [qf_sub_qf hB, mul_assoc]
      exact mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) zero_le_two)
  simp_rw [mul_pow] at h
  rw [integral_const_mul] at h
  norm_num at h
  refine le_trans (le_of_eq ?_) h
  simp only [cv, ev, sq]

omit [IsFiniteMeasure μ] [NeZero μ] ha in
/-- For a probability measure with bounded support that satisfies the midpoint integral inequality
with parameter `0`, the fourth moment of `qf B (x - b)` is at most `4 * 10 ^ 14` times the square of
the product of the second moments of `‖x - b‖` and `‖B (x - b)‖`. -/
lemma integral_qf_four_le {ν : Measure E} [IsProbabilityMeasure ν] (hν : MidpointBound ν 0)
    (hi : ∀ {f : E → ℝ}, Continuous f → Integrable f ν)
    (hs : ∀ᵐ x ∂ν, x ∈ Metric.closedBall 0 R) (B : Matrix (Fin n) (Fin n) ℝ) (b : E) :
    (∫ x, qf B (x - b) ^ 4 ∂ν) ≤
      4 * 10 ^ 14 * ((∫ x, ‖x - b‖ ^ 2 ∂ν) * ∫ x, ‖mvec B (x - b)‖ ^ 2 ∂ν) ^ 2 := by
  have hq : Continuous fun x => qf B (x - b) := (continuous_qf B).comp (by fun_prop)
  have hm : Continuous fun x => mvec B (x - b) := (continuous_mvec B).comp (by fun_prop)
  have hqi (y : E) : qf B y = ⟪y, mvec B y⟫ := by
    rw [PiLp.inner_apply]
    refine sum_congr rfl fun i _ => ?_
    simp only [mvec, RCLike.inner_apply, conj_trivial, sum_mul]
    exact sum_congr rfl fun j _ => by ring
  have h1 : (∫ x, qf B (x - b) ^ 4 ∂ν) ≤ ∫ x, ‖x - b‖ ^ 4 * ‖mvec B (x - b)‖ ^ 4 ∂ν := by
    refine integral_mono (hi (by fun_prop)) (hi (by fun_prop)) fun x => ?_
    have h2 := abs_real_inner_le_norm (x - b) (mvec B (x - b))
    rw [← hqi] at h2
    have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 4
    rwa [Even.pow_abs ⟨2, rfl⟩, mul_pow] at h3
  have h2 := sq_integral_mul_le hi (f := fun x => ‖x - b‖ ^ 4)
    (g := fun x => ‖mvec B (x - b)‖ ^ 4) (by fun_prop) (by fun_prop)
  simp only [← pow_mul, Nat.reduceMul] at h2
  have h3 := hν.integral_norm_pow_eight_le hi hs (L := fun x => x - b) (by fun_prop)
    (fun x y => by module)
  have h4 := hν.integral_norm_pow_eight_le hi hs (L := fun x => mvec B (x - b)) hm (fun x y => by
    ext i
    simp only [mvec, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, mul_sum,
      ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring)
  set I := ∫ x, ‖x - b‖ ^ 2 ∂ν
  set J := ∫ x, ‖mvec B (x - b)‖ ^ 2 ∂ν
  have hI : 0 ≤ I := integral_nonneg fun _ => sq_nonneg _
  have hJ : 0 ≤ J := integral_nonneg fun _ => sq_nonneg _
  have h5 := h2.trans (mul_le_mul h3 h4 (integral_nonneg fun _ => by positivity) (by positivity))
  rw [show (4 * 10 ^ 14 * I ^ 4) * (4 * 10 ^ 14 * J ^ 4) = (4 * 10 ^ 14 * (I * J) ^ 2) ^ 2 by
    ring] at h5
  exact h1.trans (abs_le_of_sq_le_sq h5 (by positivity) |>.trans' (le_abs_self _))

/-! ### One step of the localization argument -/

/-- The trace of the `q`-th power of the matrix `covM μ c t`. If `μ ≠ 0`, the weight
`exp (⟪c, x⟫ - t ‖x‖² / 2)` is integrable for `μ` and the coordinates are square-integrable for the
tilted measure, that matrix is the covariance matrix of the Gaussian tilt of `μ` at `(c, t)`. -/
def tr (μ : Measure E) (q : ℕ) (c : E) (t : ℝ) : ℝ := (covM μ c t ^ q).trace

/-- For a nonzero finite measure supported in a ball, the traces of the powers of the covariance
matrices of the Gaussian tilts are nonnegative. -/
lemma tr_nonneg (q : ℕ) (c : E) (t : ℝ) : 0 ≤ tr μ q c t :=
  ((covM_posSemidef ha c t).pow q).trace_nonneg

/-- For a nonzero finite measure supported in a ball, the trace of the `q`-th power of the
covariance matrix of the Gaussian tilts is regular at every `(c, t)`. -/
lemma tr_regular (q : ℕ) (c : E) (t : ℝ) : Regular c t (tr μ q) :=
  regular_trace ((covM_reg ha c t).pow q)

/-- For a nonzero finite measure supported in a ball, the trace of the `q`-th power of the
covariance matrix of the Gaussian tilts is a continuous function of `(c, t)`. -/
lemma tr_cont (q : ℕ) : Continuous fun p : E × ℝ => tr μ q p.1 p.2 := by
  have h1 : Continuous fun p : E × ℝ => covM μ p.1 p.2 :=
    continuous_matrix fun i j => cv_cont ha (by fun_prop) (by fun_prop)
  have h2 : Continuous fun p : E × ℝ => covM μ p.1 p.2 ^ q := by
    induction q with
    | zero => simpa only [pow_zero] using continuous_const
    | succ q ih => simpa only [pow_succ] using ih.matrix_mul h1
  exact h2.matrix_trace

/-- **One step of the localization argument.** Let `μ` be a nonzero finite measure supported in a
ball, let `f` be a continuous function, and let `T` be the trace of the `q`-th power of the
covariance matrix of the Gaussian tilts of `μ`, where `q ≠ 0`. On a time interval `[t₁, t₂]` of
length at most `1 / σ`, let `ω` be a continuous positive weight with `1 / ω ≤ σ ^ q` and
`ω' ≤ -r ω`, and let `H` be continuous, nonnegative and regular. Suppose that, wherever `ω T < 1`,
the images of `T` and `H` under the localization operator, with the barycentre of the tilt as drift,
are at most `r T` and `0`. If the variance of `f` under the Gaussian tilts at time `t₂` is at most
`H`, then at time `t₁` it is at most `e (H + (l F + ω T / l) / 2)` for every `l > 0`, where `F` is
the expectation of `f ^ 4`. -/
theorem localization_step (hf : Continuous f) {t₁ t₂ σ : ℝ} (h12 : t₁ < t₂) (hσ : 0 < σ)
    (hσ1 : σ * (t₂ - t₁) ≤ 1) {q : ℕ} (hq : q ≠ 0) {ω ω' r : ℝ → ℝ} (hωc : Continuous ω)
    (hω0 : ∀ s ∈ Icc t₁ t₂, 0 < ω s) (hω : ∀ s ∈ Ico t₁ t₂, HasDerivAt ω (ω' s) s)
    (hωσ : ∀ s ∈ Icc t₁ t₂, 1 ≤ ω s * σ ^ q) (hr : ∀ s ∈ Ico t₁ t₂, ω' s ≤ -(r s * ω s))
    (hop : ∀ x, ∀ s ∈ Ico t₁ t₂, ω s * tr μ q x s < 1 →
      op (drift μ x s) x s (tr μ q) ≤ r s * tr μ q x s)
    {H : E → ℝ → ℝ} (hHc : Continuous fun p : E × ℝ => H p.1 p.2)
    (hH0 : ∀ x, ∀ s ∈ Icc t₁ t₂, 0 ≤ H x s) (hHr : ∀ x, ∀ s ∈ Ico t₁ t₂, Regular x s H)
    (hHop : ∀ x, ∀ s ∈ Ico t₁ t₂, ω s * tr μ q x s < 1 → op (drift μ x s) x s H ≤ 0)
    (hend : ∀ x, cv μ f f x t₂ ≤ H x t₂) {l : ℝ} (hl : 0 < l) (c : E) :
    cv μ f f c t₁ ≤ exp 1 * (H c t₁ + (l * ev μ (fun x => f x ^ 4) c t₁ +
      ω t₁ * tr μ q c t₁ / l) / 2) := by
  have hf4 : Continuous fun x => f x ^ 4 := by fun_prop
  obtain ⟨G, hG⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn hf.continuousOn
  have hV0 (x : E) (s : ℝ) : 0 ≤ cv μ f f x s := by
    have := tilted_prob ha x s
    have hi {g : E → ℝ} (hg : Continuous g) : Integrable g (μ.tilted (shellTilt x s)) :=
      tilted_int ha hg x s
    have h := sq_integral_mul_le hi (f := f) (g := fun _ => 1) hf continuous_const
    simp only [mul_one, one_pow, integral_const, probReal_univ, one_smul] at h
    unfold cv
    rw [← sq]
    simp_rw [← sq]
    exact sub_nonneg.mpr h
  have hVm (x : E) (s : ℝ) : cv μ f f x s ≤ ev μ (fun x => f x * f x) x s :=
    sub_le_self _ (mul_self_nonneg _)
  have hm2 (x : E) (s : ℝ) : ev μ (fun x => f x * f x) x s ^ 2 ≤ ev μ (fun x => f x ^ 4) x s := by
    have := tilted_prob ha x s
    have hi {g : E → ℝ} (hg : Continuous g) : Integrable g (μ.tilted (shellTilt x s)) :=
      tilted_int ha hg x s
    have h := sq_integral_mul_le hi (f := fun x => f x * f x) (g := fun _ => 1) (by fun_prop)
      continuous_const
    simp only [mul_one, one_pow, integral_const, probReal_univ, one_smul] at h
    refine h.trans (le_of_eq (integral_congr_ae (ae_of_all _ fun x => ?_)))
    simp only
    ring
  have hG40 (x : E) (s : ℝ) : 0 ≤ ev μ (fun x => f x ^ 4) x s := (sq_nonneg _).trans (hm2 x s)
  let φ (s : ℝ) := exp (σ * (s - t₁))
  have hφd (s : ℝ) : HasDerivAt φ (σ * φ s) s := by
    unfold φ
    convert (((hasDerivAt_id' s).sub_const t₁).const_mul σ).exp using 1
    ring
  have hφ1 (s : ℝ) (hs : s ≤ t₂) : φ s ≤ exp 1 := by
    unfold φ
    rw [exp_le_exp]
    exact (mul_le_mul_of_nonneg_left (by linarith) hσ.le).trans hσ1
  have hφ0 (s : ℝ) : 0 < φ s := exp_pos _
  have he : (0 : ℝ) < exp 1 := exp_pos 1
  let S (x : E) (s : ℝ) := H x s + (l * ev μ (fun x => f x ^ 4) x s + ω s * tr μ q x s / l) / 2
  -- where the weighted trace is at least `1`, the variance is dominated
  have hbad (x : E) (s : ℝ) (hs : s ∈ Icc t₁ t₂) (h : 1 ≤ ω s * tr μ q x s) :
      cv μ f f x s ≤ S x s := by
    set m := ev μ (fun x => f x * f x) x s
    have h1 : m ≤ (l * m ^ 2 + 1 / l) / 2 := by
      have h2 : 0 ≤ (l * m - 1) ^ 2 / (2 * l) := by positivity
      have e : (l * m - 1) ^ 2 / (2 * l) = (l * m ^ 2 + 1 / l) / 2 - m := by field_simp; ring
      linarith
    have h3 : l * m ^ 2 ≤ l * ev μ (fun x => f x ^ 4) x s :=
      mul_le_mul_of_nonneg_left (hm2 x s) hl.le
    have h4 : 1 / l ≤ ω s * tr μ q x s / l := by gcongr
    have h5 := hH0 x s hs
    have h6 := hVm x s
    change _ ≤ H x s + (l * ev μ (fun x => f x ^ 4) x s + ω s * tr μ q x s / l) / 2
    linarith
  have hS0 (x : E) (s : ℝ) (hs : s ∈ Icc t₁ t₂) : 0 ≤ S x s := by
    have h1 := hH0 x s hs
    have h2 := mul_nonneg hl.le (hG40 x s)
    have h3 := div_nonneg (mul_nonneg (hω0 s hs).le (tr_nonneg ha q x s)) hl.le
    change 0 ≤ H x s + (l * ev μ (fun x => f x ^ 4) x s + ω s * tr μ q x s / l) / 2
    linarith
  have hmax := max_principle (t₀ := t₁) (T := t₂)
    (u := fun x s => φ s * cv μ f f x s - exp 1 * S x s) (K := exp 1 * (G * G)) (M := n * R ^ 2)
    h12 (by positivity) ?_ ?_ ?_ ?_ c
  · have h1 : φ t₁ = 1 := by simp [φ]
    rw [h1, one_mul] at hmax
    exact sub_nonpos.mp hmax
  · have hc1 : Continuous fun p : E × ℝ => φ p.2 := by unfold φ; fun_prop
    refine (hc1.mul (cv_cont ha hf hf)).sub (continuous_const.mul (hHc.add ?_))
    exact ((continuous_const.mul (ev_cont ha hf4)).add
      (((hωc.comp continuous_snd).mul (tr_cont ha q)).div_const l)).div_const 2
  · intro x s hs
    have h1 := ev_abs_le ha (f := fun x => f x * f x) (G := G * G) (fun y hy => by
      have := hG y hy
      rw [Real.norm_eq_abs] at this
      rw [abs_mul]
      exact mul_le_mul this this (abs_nonneg _) ((abs_nonneg _).trans this)) x s
    have h2 := (hVm x s).trans ((le_abs_self _).trans h1)
    have h3 := mul_le_mul (hφ1 s hs.2) h2 (hV0 x s) he.le
    have h4 := mul_nonneg he.le (hS0 x s hs)
    linarith
  · intro x
    have ht₂ : t₂ ∈ Icc t₁ t₂ := ⟨h12.le, le_rfl⟩
    have h1 := mul_le_mul (hφ1 t₂ le_rfl) (hend x) (hV0 x t₂) he.le
    have h2 : H x t₂ ≤ S x t₂ := by
      have h2 := mul_nonneg hl.le (hG40 x t₂)
      have h3 := div_nonneg (mul_nonneg (hω0 t₂ ht₂).le (tr_nonneg ha q x t₂)) hl.le
      change H x t₂ ≤ H x t₂ + (l * ev μ (fun x => f x ^ 4) x t₂ + ω t₂ * tr μ q x t₂ / l) / 2
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 he.le
    linarith
  · intro x s hs hpos
    have hs' : s ∈ Icc t₁ t₂ := ⟨hs.1, hs.2.le⟩
    have hlt : ω s * tr μ q x s < 1 := by
      by_contra! h
      have h1 := mul_le_mul (hφ1 s hs'.2) (hbad x s hs' h) (hV0 x s) he.le
      linarith
    have hrV := cv_regular ha hf hf x s
    have hr1 := (regular_timeFn x (hφd s).differentiableAt).mul hrV
    have hrG := (ev_regular ha hf4 x s).const_mul l
    have hrT := (regular_timeFn x (hω s hs).differentiableAt).mul (tr_regular ha q x s)
    have hrT' := hrT.const_mul (1 / l)
    have hr2 := (hrG.add hrT').const_mul (1 / 2)
    have hr3 := ((hHr x s hs).add hr2).const_mul (exp 1)
    have eS : (fun x s => φ s * cv μ f f x s - exp 1 * S x s) = fun x s =>
        φ s * cv μ f f x s - exp 1 * (H x s + 1 / 2 * (l * ev μ (fun x => f x ^ 4) x s +
          1 / l * (ω s * tr μ q x s))) := by
      funext x s
      simp only [S]
      ring
    rw [eS]
    refine ⟨hr1.sub hr3, drift μ x s, drift_le ha x s, ?_⟩
    rw [hr1.op_sub hr3, hrV.op_time_mul _ (hφd s).differentiableAt, (hφd s).deriv,
      op_cv ha hf hf, ((hHr x s hs).add hr2).op_const_mul, (hHr x s hs).op_add hr2,
      (hrG.add hrT').op_const_mul, hrG.op_add hrT', (ev_regular ha hf4 x s).op_const_mul,
      ev_op ha hf4, mul_zero, zero_add, hrT.op_const_mul,
      (tr_regular ha q x s).op_time_mul _ (hω s hs).differentiableAt, (hω s hs).deriv]
    -- the variance part
    have hcov : tr μ q x s ≤ σ ^ q := by
      have h1 := hωσ s hs'
      have h2 : ω s * tr μ q x s ≤ ω s * σ ^ q := hlt.le.trans h1
      exact le_of_mul_le_mul_left h2 (hω0 s hs')
    have h3 := norm_sq_grad_le ha hf x s hσ.le
      (variance_le_of_trace ha x s hq hσ.le hcov)
    rw [norm_sq_grad] at h3
    simp_rw [sq] at h3
    have h4 : 0 ≤ φ s * (σ * cv μ f f x s -
        ∑ k, cv μ (fun x => x k) f x s * cv μ (fun x => x k) f x s) :=
      mul_nonneg (hφ0 s).le (sub_nonneg.mpr h3)
    -- the trace part
    have h5 : ω' s * tr μ q x s + ω s * op (drift μ x s) x s (tr μ q) ≤ 0 := by
      have h6 := mul_le_mul_of_nonneg_right (hr s hs) (tr_nonneg ha q x s)
      have h7 := mul_le_mul_of_nonneg_left (hop x s hs hlt) (hω0 s hs').le
      linarith
    have h8 := hHop x s hs hlt
    have h9 : exp 1 * (op (drift μ x s) x s H + 1 / 2 * (1 / l * (ω' s * tr μ q x s +
        ω s * op (drift μ x s) x s (tr μ q)))) ≤ 0 := by
      refine mul_nonpos_of_nonneg_of_nonpos he.le ?_
      have h10 : 1 / l * (ω' s * tr μ q x s + ω s * op (drift μ x s) x s (tr μ q)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) h5
      linarith
    linarith

end MathlibExt.Probability.ThinShell.Localization
