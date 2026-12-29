/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Geometry.KLSSubpolynomialBound.Internal.TiltInequality
import MathlibExt.Probability.Geometry.KLSSubpolynomialBound.Internal.Calculus
import MathlibExt.Probability.Geometry.KLSSubpolynomialBound.Internal.PowerTrace
import MathlibExt.Probability.Moments.CorrelationCauchySchwarz

/-!
# Growth of traces of powers of the covariance matrix

The trace of the `q`-th power of the covariance matrix of the Gaussian tilts of a measure with
bounded support grows at a rate at most `q (q - 1) / 2` times the best constant in the variance
inequality for quadratic forms.
-/

open MeasureTheory Real Set Filter Topology Finset Matrix
open scoped ENNReal RealInnerProductSpace

@[expose] public noncomputable section
namespace MathlibExt.Probability.ThinShell.Localization

variable {n : ℕ} {c : EuclideanSpace ℝ (Fin n)} {t : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-! ### Fields of matrices -/

section MatrixField

variable {P Q : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ}

/-- A matrix-valued function on `ℝⁿ × ℝ` is regular at `(c, t)` when all its entries are regular
there. -/
def MReg (c : E) (t : ℝ) (P : E → ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j, Regular c t (fun x s => P x s i j)

/-- The operator applied to all entries of a matrix field. -/
private def opM (b : Fin n → ℝ) (c : E) (t : ℝ) (P : E → ℝ → Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => op b c t (fun x s => P x s i j)

/-- The slopes of all entries of a matrix field. -/
private def slM (c : E) (t : ℝ) (P : E → ℝ → Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => slopeAt c t (fun x s => P x s i j) k

private lemma MReg.mul (hP : MReg c t P) (hQ : MReg c t Q) :
    MReg c t (fun x s => P x s * Q x s) := by
  intro i j
  simp_rw [Matrix.mul_apply]
  exact Regular.sum (U := fun l x s => P x s i l * Q x s l j) fun l => (hP i l).mul (hQ l j)

private lemma MReg.one : MReg c t (fun _ _ => (1 : Matrix (Fin n) (Fin n) ℝ)) := fun _ _ =>
  regular_const c t _

/-- The powers of a matrix-valued function that is regular at `(c, t)` are regular there. -/
lemma MReg.pow (hP : MReg c t P) (m : ℕ) : MReg c t (fun x s => P x s ^ m) := by
  induction m with
  | zero => simpa only [pow_zero] using MReg.one
  | succ m ih => simpa only [pow_succ] using ih.mul hP

private lemma opM_mul (hP : MReg c t P) (hQ : MReg c t Q) (b : Fin n → ℝ) :
    opM b c t (fun x s => P x s * Q x s) =
      opM b c t P * Q c t + P c t * opM b c t Q + ∑ k, slM c t P k * slM c t Q k := by
  ext i j
  simp only [opM, Matrix.of_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, slM]
  rw [Regular.op_sum (U := fun l x s => P x s i l * Q x s l j) fun l => (hP i l).mul (hQ l j),
    sum_comm, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun l _ => (hP i l).op_mul (hQ l j) b

private lemma slM_mul (hP : MReg c t P) (hQ : MReg c t Q) (k : Fin n) :
    slM c t (fun x s => P x s * Q x s) k = slM c t P k * Q c t + P c t * slM c t Q k := by
  ext i j
  simp only [Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply, slM]
  have hd := (HasDerivAt.fun_sum (u := univ) (A := fun l s =>
    line (fun x r => P x r i l * Q x r l j) c t k s) (fun l _ =>
      (((hP i l).mul (hQ l j)).space k 0).hasDerivAt)).deriv
  change deriv (fun s => ∑ l, line (fun x r => P x r i l * Q x r l j) c t k s) 0 = _
  rw [hd, ← sum_add_distrib]
  exact sum_congr rfl fun l _ => (hP i l).slope_mul (hQ l j) k

private lemma opM_one (b : Fin n → ℝ) :
    opM b c t (fun _ _ => (1 : Matrix (Fin n) (Fin n) ℝ)) = 0 := by
  ext i j
  exact op_const b c t _

private lemma slM_pow (hP : MReg c t P) (k : Fin n) (m : ℕ) :
    slM c t (fun x s => P x s ^ m) k =
      ∑ i ∈ Finset.range m, P c t ^ i * slM c t P k * P c t ^ (m - 1 - i) := by
  induction m with
  | zero =>
    ext i j
    simp [slM, slopeAt]
  | succ m ih =>
    simp only [pow_succ]
    rw [slM_mul (hP.pow m) hP, ih, sum_range_succ, Matrix.sum_mul]
    simp only [add_tsub_cancel_right, tsub_self, pow_zero, Matrix.mul_one]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [Matrix.mul_assoc _ _ (P c t), ← pow_succ]
    congr 2
    have := Finset.mem_range.mp hi
    omega

/-- The trace of a matrix-valued function that is regular at `(c, t)` is regular there. -/
lemma regular_trace (hP : MReg c t P) : Regular c t (fun x s => (P x s).trace) := by
  simp only [Matrix.trace, Matrix.diag_apply]
  exact Regular.sum (U := fun i x s => P x s i i) fun i => hP i i

private lemma op_trace (hP : MReg c t P) (b : Fin n → ℝ) :
    op b c t (fun x s => (P x s).trace) = (opM b c t P).trace := by
  simp only [Matrix.trace, Matrix.diag_apply]
  exact Regular.op_sum (U := fun i x s => P x s i i) (fun i => hP i i) b

/-- A bound for the operator applied to the trace of a power of a matrix field that is positive
semidefinite at the given point and whose image under the operator is the opposite of its square. -/
private lemma op_trace_pow_le (hP : MReg c t P) (b : Fin n → ℝ) (hpos : (P c t).PosSemidef)
    (hop : opM b c t P = -(P c t * P c t)) (hs : ∀ k, (slM c t P k).IsSymm) (m : ℕ) :
    op b c t (fun x s => (P x s ^ m).trace) ≤
      m * (m - 1) / 2 * ∑ k, (P c t ^ (m - 2) * slM c t P k * slM c t P k).trace := by
  set A := P c t with hA
  let H := slM c t P
  let X (r : ℕ) := ∑ k, (A ^ r * H k * H k).trace
  suffices h : ∀ m j : ℕ, (opM b c t (fun x s => P x s ^ m) * A ^ j).trace ≤
      m * (m - 1) / 2 * X (m + j - 2) by
    rw [op_trace (hP.pow m)]
    simpa using h m 0
  intro m
  induction m with
  | zero => intro j; simp [opM_one]
  | succ m ih =>
    intro j
    have e : opM b c t (fun x s => P x s ^ (m + 1)) = opM b c t (fun x s => P x s ^ m) * A +
        A ^ m * opM b c t P + ∑ k, slM c t (fun x s => P x s ^ m) k * H k := by
      simp only [pow_succ]
      exact opM_mul (hP.pow m) hP b
    have h1 : (A ^ m * opM b c t P * A ^ j).trace ≤ 0 := by
      rw [hop, show A ^ m * -(A * A) * A ^ j = -(A ^ m * (A * A) * A ^ j) by
        simp only [Matrix.mul_neg, Matrix.neg_mul], ← sq, ← pow_add, ← pow_add, Matrix.trace_neg,
        neg_nonpos]
      exact (hpos.pow _).trace_nonneg
    have h2 : ((∑ k, slM c t (fun x s => P x s ^ m) k * H k) * A ^ j).trace ≤
        m * X (m + j - 1) := by
      rw [Matrix.sum_mul, Matrix.trace_sum]
      unfold X
      rw [mul_sum]
      refine sum_le_sum fun k _ => ?_
      rw [slM_pow hP, Matrix.sum_mul, Matrix.sum_mul, Matrix.trace_sum]
      refine (sum_le_sum (g := fun _ => (A ^ (m + j - 1) * H k * H k).trace) fun i hi => ?_).trans
        (by simp)
      have him := Finset.mem_range.mp hi
      rw [Matrix.trace_mul_comm, show A ^ j * (A ^ i * slM c t P k * A ^ (m - 1 - i) * H k) =
        A ^ (j + i) * H k * A ^ (m - 1 - i) * H k by
          rw [pow_add]; simp only [Matrix.mul_assoc]; rfl]
      refine (trace_pow_mul_pow_mul_le hpos (hs k) _ _).trans_eq ?_
      congr 4
      omega
    have h3 := ih (j + 1)
    rw [e, Matrix.add_mul, Matrix.add_mul, Matrix.trace_add, Matrix.trace_add, Matrix.mul_assoc,
      ← pow_succ']
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [CharP.cast_eq_zero, zero_mul, zero_div] at h2 h3
      simp only [zero_add, Nat.cast_one, sub_self, mul_zero, zero_div, zero_mul]
      linarith
    rw [show m + (j + 1) - 2 = m + j - 1 by omega] at h3
    rw [show m + 1 + j - 2 = m + j - 1 by omega]
    push_cast
    linarith

end MatrixField

/-! ### Quadratic forms and the covariance matrix -/

/-- The quadratic form `∑ᵢⱼ Bᵢⱼ yᵢ yⱼ` of a matrix `B`. -/
def qf (B : Matrix (Fin n) (Fin n) ℝ) (y : E) : ℝ := ∑ i, ∑ j, B i j * (y i * y j)

/-- The image `B y` of a vector `y` under a matrix `B`. -/
def mvec (B : Matrix (Fin n) (Fin n) ℝ) (y : E) : E := WithLp.toLp 2 fun i => ∑ j, B i j * y j

/-- The quadratic form of a matrix is continuous. -/
lemma continuous_qf (B : Matrix (Fin n) (Fin n) ℝ) : Continuous (qf B) := by
  unfold qf
  fun_prop

/-- The linear map of a matrix is continuous. -/
lemma continuous_mvec (B : Matrix (Fin n) (Fin n) ℝ) : Continuous (mvec B) := by
  unfold mvec
  fun_prop

/-- The variance inequality for quadratic forms centred at `b`, with constant `P`: for every
symmetric matrix `B`, the difference of `∫ qf B (x - b) ^ 2` and `(∫ qf B (x - b)) ^ 2` (the
variance of `qf B (x - b)`, if `ν` is a probability measure and this function is square-integrable)
is at most `P` times `∫ ‖B (x - b)‖ ^ 2`. -/
def QuadBound (ν : Measure E) (b : E) (P : ℝ) : Prop :=
  ∀ B : Matrix (Fin n) (Fin n) ℝ, B.IsSymm →
    (∫ x, qf B (x - b) ^ 2 ∂ν) - (∫ x, qf B (x - b) ∂ν) ^ 2 ≤ P * ∫ x, ‖mvec B (x - b)‖ ^ 2 ∂ν

variable {μ : Measure (EuclideanSpace ℝ (Fin n))} {R : ℝ}
variable [IsFiniteMeasure μ] [NeZero μ] (ha : ∀ᵐ x ∂μ, x ∈ Metric.closedBall 0 R)

/-- The matrix with entries `∫ xᵢ xⱼ - (∫ xᵢ) (∫ xⱼ)`, the integrals being taken against
`μ.tilted (shellTilt c t)`. If `μ ≠ 0`, the weight `exp (⟪c, x⟫ - t ‖x‖² / 2)` is integrable for `μ`
and the coordinates are square-integrable for the tilted measure, this is the covariance matrix of
the Gaussian tilt of `μ` at `(c, t)`. -/
def covM (μ : Measure E) (c : E) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => cv μ (fun x => x i) (fun x => x j) c t

include ha

/-- For a nonzero finite measure supported in a ball, the covariance matrix of the Gaussian tilts is
regular at every `(c, t)`. -/
lemma covM_reg (c : E) (t : ℝ) : MReg c t (covM μ) := fun i j =>
  cv_regular ha (g := fun x : E => x i) (f := fun x : E => x j) (by fun_prop) (by fun_prop) c t

private lemma integral_coord_sub_bary (c : E) (t : ℝ) (i : Fin n) :
    (∫ x : E, (x i - bary μ c t i) ∂μ.tilted (shellTilt c t)) = 0 := by
  have := tilted_prob ha c t
  rw [integral_sub (tilted_int ha (by fun_prop) c t) (integrable_const _), integral_const,
    probReal_univ, one_smul]
  exact sub_self _

private lemma covM_apply (c : E) (t : ℝ) (i j : Fin n) : covM μ c t i j =
    ∫ x, (x i - bary μ c t i) * (x j - bary μ c t j) ∂μ.tilted (shellTilt c t) := by
  have := tilted_prob ha c t
  set b := bary μ c t with hb
  have hi {g : E → ℝ} (hg : Continuous g) : Integrable g (μ.tilted (shellTilt c t)) :=
    tilted_int ha hg c t
  have e : (fun x : E => (x i - b i) * (x j - b j)) =
      fun x => x i * x j - b j * (x i - b i) - b i * x j := by
    funext x; ring
  rw [e, integral_sub (hi (by fun_prop)) (hi (by fun_prop)), integral_sub (hi (by fun_prop))
    (hi (by fun_prop)), integral_const_mul, integral_const_mul, integral_coord_sub_bary ha,
    mul_zero, sub_zero]
  rfl

private lemma slM_covM_apply (c : E) (t : ℝ) (i j k : Fin n) : slM c t (covM μ) k i j =
    ∫ x, (x i - bary μ c t i) * (x j - bary μ c t j) * (x k - bary μ c t k)
      ∂μ.tilted (shellTilt c t) := by
  have := tilted_prob ha c t
  set b := bary μ c t with hb
  have hi {g : E → ℝ} (hg : Continuous g) : Integrable g (μ.tilted (shellTilt c t)) :=
    tilted_int ha hg c t
  have hci : Continuous fun x : E => x i := by fun_prop
  have hcj : Continuous fun x : E => x j := by fun_prop
  have hr1 := ev_regular ha (hci.mul hcj) c t
  have hr2 := ev_regular ha hci c t
  have hr3 := ev_regular ha hcj c t
  have hsl : slM c t (covM μ) k i j = slopeAt c t (fun x s => ev μ (fun x : E => x i * x j) x s -
      ev μ (fun x : E => x i) x s * ev μ (fun x : E => x j) x s) k := rfl
  rw [hsl, show (fun x s => ev μ (fun x : E => x i * x j) x s -
      ev μ (fun x : E => x i) x s * ev μ (fun x : E => x j) x s) =
      fun x s => ev μ ((fun x : E => x i) * fun x : E => x j) x s -
        (fun x s => ev μ (fun x : E => x i) x s * ev μ (fun x : E => x j) x s) x s from rfl,
    slopeAt_sub hr1 (hr2.mul hr3), hr2.slope_mul hr3, ev_slope_cv ha (hci.mul hcj),
    ev_slope_cv ha hci, ev_slope_cv ha hcj]
  have hbi (l : Fin n) : ev μ (fun x : E => x l) c t = b l := rfl
  have e : (fun x : E => (x i - b i) * (x j - b j) * (x k - b k)) =
      fun x => x k * (x i * x j) - b k * (x i * x j) - b j * (x k * x i) + b j * b k * x i -
        b i * (x k * x j) + b i * b j * (x k - b k) + b i * b k * x j := by
    funext x; ring
  rw [e, integral_add (hi (by fun_prop)) (hi (by fun_prop)), integral_add (hi (by fun_prop))
    (hi (by fun_prop)), integral_sub (hi (by fun_prop)) (hi (by fun_prop)),
    integral_add (hi (by fun_prop)) (hi (by fun_prop)), integral_sub (hi (by fun_prop))
    (hi (by fun_prop)), integral_sub (hi (by fun_prop)) (hi (by fun_prop))]
  simp only [integral_const_mul]
  rw [integral_coord_sub_bary ha]
  simp only [cv, hbi]
  change ev μ (fun x : E => x k * (x i * x j)) c t - b k * ev μ (fun x : E => x i * x j) c t -
    ((ev μ (fun x : E => x k * x i) c t - b k * b i) * b j +
      b i * (ev μ (fun x : E => x k * x j) c t - b k * b j)) =
    ev μ (fun x : E => x k * (x i * x j)) c t - b k * ev μ (fun x : E => x i * x j) c t -
      b j * ev μ (fun x : E => x k * x i) c t + b j * b k * ev μ (fun x : E => x i) c t -
      b i * ev μ (fun x : E => x k * x j) c t + b i * b j * 0 +
      b i * b k * ev μ (fun x : E => x j) c t
  rw [hbi, hbi]
  ring

/-- For a nonzero finite measure supported in a ball, the quadratic form at `θ` of the covariance
matrix of a Gaussian tilt with barycentre `b` is the integral of the square of `∑ᵢ θᵢ (xᵢ - bᵢ)`. -/
lemma sum_covM (c : E) (t : ℝ) (θ : Fin n → ℝ) :
    (∑ i, θ i * ∑ j, covM μ c t i j * θ j) =
      ∫ x, (∑ i, θ i * (x i - bary μ c t i)) ^ 2 ∂μ.tilted (shellTilt c t) := by
  have hi {g : E → ℝ} (hg : Continuous g) : Integrable g (μ.tilted (shellTilt c t)) :=
    tilted_int ha hg c t
  simp_rw [covM_apply ha, sq, sum_mul_sum, mul_sum, ← integral_mul_const, ← integral_const_mul]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi (by fun_prop)]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi (by fun_prop)]
  refine sum_congr rfl fun j _ => ?_
  exact integral_congr_ae (ae_of_all _ fun x => by simp only; ring)

private lemma covM_symm (c : E) (t : ℝ) : (covM μ c t).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, covM_apply ha, covM_apply ha]
  exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)

/-- For a nonzero finite measure supported in a ball, the covariance matrices of the Gaussian tilts
are positive semidefinite. -/
lemma covM_posSemidef (c : E) (t : ℝ) : (covM μ c t).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun θ => ?_
  · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact covM_symm ha c t
  · have h := sum_covM ha c t θ
    simp only [star_trivial, dotProduct, Matrix.mulVec]
    rw [h]
    exact integral_nonneg fun _ => sq_nonneg _

omit [IsFiniteMeasure μ] [NeZero μ] ha in
/-- The Cauchy–Schwarz inequality for two continuous functions and a measure for which all
continuous functions are integrable. -/
lemma sq_integral_mul_le {ν : Measure E} (hi : ∀ {f : E → ℝ}, Continuous f → Integrable f ν)
    {f g : E → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ x, f x * g x ∂ν) ^ 2 ≤ (∫ x, f x ^ 2 ∂ν) * ∫ x, g x ^ 2 ∂ν := by
  have h2 {u : E → ℝ} (hu : Continuous u) : MemLp u 2 ν :=
    (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mpr (hi (hu.pow 2))
  have h := CDIS.cauchy_schwarz (h2 hf) (h2 hg)
  rw [← sq_abs]
  exact (le_sqrt (abs_nonneg _) (by positivity)).mp (h.1.trans h.2.1)

/-- The trace of `B A B` is the integral of the squared norm of the image under `B`. -/
private lemma trace_mul_covM_mul (c : E) (t : ℝ) {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm) :
    (B * covM μ c t * B).trace =
      ∫ x, ‖mvec B (x - bary μ c t)‖ ^ 2 ∂μ.tilted (shellTilt c t) := by
  have hi {g : E → ℝ} (hg : Continuous g) : Integrable g (μ.tilted (shellTilt c t)) :=
    tilted_int ha hg c t
  have h1 : (B * covM μ c t * B).trace = ∑ i, ∑ j, B i j * ∑ k, covM μ c t j k * B i k := by
    rw [Matrix.trace]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_assoc, Matrix.mul_apply]
    refine sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_apply]
    congr 1
    exact sum_congr rfl fun k _ => by rw [hB.apply i k]
  rw [h1]
  simp_rw [sum_covM ha c t, EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum _ fun i _ => hi (by unfold mvec; fun_prop)]
  rfl

/-- The variance inequality for quadratic forms gives the Cauchy–Schwarz inequality for the third
central moments that is used in the trace inequality. -/
private lemma third_moment_cauchy (c : E) (t : ℝ) {P : ℝ}
    (hP : QuadBound (μ.tilted (shellTilt c t)) (bary μ c t) P) (θ : Fin n → ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsSymm) :
    (∑ i, θ i * ∑ j, ∑ k, B j k * slM c t (covM μ) i j k) ^ 2 ≤
      (∑ i, θ i * ∑ j, covM μ c t i j * θ j) * (P * (B * covM μ c t * B).trace) := by
  have := tilted_prob ha c t
  set ν := μ.tilted (shellTilt c t) with hν
  set b := bary μ c t with hb
  have hi {g : E → ℝ} (hg : Continuous g) : Integrable g ν := tilted_int ha hg c t
  let L (x : E) := ∑ i, θ i * (x i - b i)
  have hL : Continuous L := by unfold L; fun_prop
  have hq : Continuous fun x => qf B (x - b) := (continuous_qf B).comp (by fun_prop)
  have hL0 : (∫ x, L x ∂ν) = 0 := by
    unfold L
    rw [integral_finsetSum _ fun i _ => hi (by fun_prop)]
    refine sum_eq_zero fun i _ => ?_
    rw [integral_const_mul, hν, hb, integral_coord_sub_bary ha, mul_zero]
  set m := ∫ x, qf B (x - b) ∂ν with hm
  have h1 : (∑ i, θ i * ∑ j, ∑ k, B j k * slM c t (covM μ) i j k) =
      ∫ x, L x * (qf B (x - b) - m) ∂ν := by
    have h2 : (∫ x, L x * (qf B (x - b) - m) ∂ν) = ∫ x, L x * qf B (x - b) ∂ν := by
      simp_rw [mul_sub]
      rw [integral_sub (hi (by fun_prop)) (hi (by fun_prop)), integral_mul_const, hL0, zero_mul,
        sub_zero]
    rw [h2]
    simp_rw [slM_covM_apply ha, L, qf, sum_mul, mul_sum, ← integral_const_mul]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun k _ => hi (by fun_prop)]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hi (by fun_prop)]
    refine sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun k _ => hi (by fun_prop)]
    refine sum_congr rfl fun k _ => integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [PiLp.sub_apply, ← hb]
    ring
  rw [h1, sum_covM ha, trace_mul_covM_mul ha c t hB]
  refine (sq_integral_mul_le hi hL (hq.sub continuous_const)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (integral_nonneg fun _ => sq_nonneg _)
  refine le_trans (le_of_eq ?_) (hP B hB)
  change (∫ x, (qf B (x - b) - m) ^ 2 ∂ν) = _
  have e : (fun x => (qf B (x - b) - m) ^ 2) =
      fun x => qf B (x - b) ^ 2 - 2 * m * qf B (x - b) + m ^ 2 := by
    funext x; ring
  rw [e, integral_add (hi (by fun_prop)) (integrable_const _), integral_sub (hi (by fun_prop))
    (hi (by fun_prop)), integral_const_mul, integral_const, probReal_univ, one_smul, ← hm]
  ring

private lemma opM_covM (c : E) (t : ℝ) :
    opM (drift μ c t) c t (covM μ) = -(covM μ c t * covM μ c t) := by
  ext i j
  rw [Matrix.neg_apply, Matrix.mul_apply]
  refine (op_cv ha (g := fun x : E => x i) (f := fun x : E => x j) (by fun_prop) (by fun_prop)
    c t).trans ?_
  congr 1
  refine sum_congr rfl fun k _ => ?_
  congr 1
  exact (covM_symm ha c t).apply i k

/-- **Growth of the trace of a power of the covariance matrix.** Let `μ` be a nonzero finite measure
supported in a ball, and suppose that its Gaussian tilt at `(c, t)` satisfies the variance
inequality for quadratic forms, centred at the barycentre of the tilt, with constant `P ≥ 0`. Then,
for `q ≥ 3`, the image of the trace of the `q`-th power of the covariance matrix under the
localization operator, with the barycentre of the tilt as drift, is at most `q (q - 1) / 2 * P`
times this trace at `(c, t)`. -/
theorem op_trace_covM_pow_le (c : E) (t : ℝ) {P : ℝ} (hP0 : 0 ≤ P)
    (hP : QuadBound (μ.tilted (shellTilt c t)) (bary μ c t) P) {q : ℕ} (hq : 3 ≤ q) :
    op (drift μ c t) c t (fun x s => (covM μ x s ^ q).trace) ≤
      q * (q - 1) / 2 * (P * (covM μ c t ^ q).trace) := by
  have hs (k : Fin n) : (slM c t (covM μ) k).IsSymm := by
    ext i j
    rw [Matrix.transpose_apply, slM_covM_apply ha, slM_covM_apply ha]
    exact integral_congr_ae (ae_of_all _ fun x => by simp only; ring)
  have h1 := op_trace_pow_le (covM_reg ha c t) (drift μ c t) (covM_posSemidef ha c t)
    (opM_covM ha c t) hs q
  have h2 := sum_trace_pow_mul_le (covM_posSemidef ha c t) (H := slM c t (covM μ))
    (fun i j k => by
      rw [slM_covM_apply ha, slM_covM_apply ha]
      exact integral_congr_ae (ae_of_all _ fun x => by simp only; ring)) hs hP0
    (fun θ B hB => third_moment_cauchy ha c t hP θ B hB) (m := q - 2) (by omega)
  rw [show q - 2 + 2 = q by omega] at h2
  refine h1.trans (mul_le_mul_of_nonneg_left h2 ?_)
  have : (3 : ℝ) ≤ q := by exact_mod_cast hq
  exact div_nonneg (mul_nonneg (by linarith) (by linarith)) zero_le_two

end MathlibExt.Probability.ThinShell.Localization
