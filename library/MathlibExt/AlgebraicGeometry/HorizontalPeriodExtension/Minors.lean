/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.Deck
public import MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.Jacobi
public import MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.Vertical
import MathlibExt.Analysis.Matrix.DeterminantDerivative
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.Linarith

/-!
# Minors of the untwisted frame

A minor samples the vectors of a frame against a tuple of fixed linear functionals. For
`0 ≤ Re z ≤ 1` and `Im z ≥ 1` a single polynomial in height controls the squared norms
of all minors from a finite list of functionals, relative to the norm of the flat Gram
determinant.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension

open CategoryTheory
open MathlibExt.Geometry.RationalHodgeStructures
open MathlibExt.Geometry.LimitingHodgeStructures

variable {V : ModuleCat.{0} ℚ} {C : RationalComplexification V}
  {r : ℕ} {e : C.complexSpace ≃ₗ[ℂ] EuclideanSpace ℂ (Fin r)} {w : ℤ}
  (H : PolarizedPeriodVariation C e w)

local notation "E" => EuclideanSpace ℂ (Fin r)

variable {b : ℕ} {z : ℂ} {p : ℤ}
local notation "N₀" => truncatedComplexLog C e H b

/-- The finite exponential in Euclidean coordinates is a polynomial with
continuous endomorphism coefficients. -/
theorem flow_polynomial (b : ℕ) : ∃ A : ℕ → E →L[ℂ] E, ∀ (z : ℂ) (x : E),
    flow H b z x = ∑ i ∈ Finset.range b, z ^ i • A i x := by
  let T := truncatedComplexLog C e H b
  let A i := (e.toLinearMap.comp ((T ^ i).comp e.symm.toLinearMap)).toContinuousLinearMap
  refine ⟨fun i => (i.factorial : ℂ)⁻¹ • A i, fun z x => ?_⟩
  change e (truncatedExp C T b z (e.symm x)) = _
  rw [truncatedExp, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, map_smul, smul_apply, smul_smul, div_eq_mul_inv]
  rfl

/-- Applying the finite exponential to a varying vector preserves complex
differentiability if both the time and vector are complex differentiable. -/
theorem flow_differentiable (b : ℕ) {f : ℂ → ℂ} {s : ℂ → E}
    (df : DifferentiableAt ℂ f z) (ds : DifferentiableAt ℂ s z) :
    DifferentiableAt ℂ (fun t => flow H b (f t) (s t)) z := by
  obtain ⟨A, hA⟩ := flow_polynomial H b
  simp_rw [hA]
  apply DifferentiableAt.fun_sum
  exact fun i _ => (df.pow i).smul ((A i).differentiableAt.comp z ds)

/-- For `0 ≤ Re z ≤ 1` and `y = Im z ≥ 1`, the norm of the exponential at order `b` and time
`-z` applied to a vector is bounded by a fixed positive constant times `y^b` times its norm.
-/
theorem flow_bound (b : ℕ) : ∃ K : ℝ, 0 < K ∧ ∀ z : ℂ, z.re ∈ Set.Icc (0 : ℝ) 1 →
    1 ≤ z.im → ∀ x : E, ‖flow H b (-z) x‖ ≤ K * z.im ^ b * ‖x‖ := by
  obtain ⟨A, hA⟩ := flow_polynomial H b
  let K := ∑ i ∈ Finset.range b, (2 : ℝ) ^ i * ‖A i‖
  have hk : 0 ≤ K := Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨K + 1, by positivity, fun z hz hy x => ?_⟩
  have hp : 0 < z.im := zero_lt_one.trans_le hy
  have hn : ‖-z‖ ≤ 2 * z.im := by
    rw [norm_neg]
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    rw [abs_of_nonneg hz.1, abs_of_pos hp]
    linarith [hz.2]
  rw [hA]
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      (show (0 : ℝ) ≤ 1 by norm_num) : K ≤ K + 1) (pow_nonneg hp.le b)) (norm_nonneg x)))
  unfold K
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [norm_smul, norm_pow]
  apply (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hn i) ((A i).le_opNorm x)
    (norm_nonneg _) (by positivity)).trans
  rw [mul_pow]
  have h := pow_le_pow_right₀ hy (Finset.mem_range.mp hi).le
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2 : ℝ)^i))
    (by positivity : 0 ≤ ‖A i‖ * ‖x‖)).trans_eq (by ring)

variable {k : ℕ}

/-- Determinant obtained by sampling the frame at the chosen functionals
after applying the prescribed untwisting operator. -/
def minor (b : ℕ) (z : ℂ) (s : Fin k → E) (l : Fin k → E →L[ℂ] ℂ) : ℂ :=
  (samples (fun i => flow H b (-z) (s i)) l).det

/-- A row combination rescales every minor by its determinant. -/
theorem minor_combine (b : ℕ) (A : Matrix (Fin k) (Fin k) ℂ) (s : Fin k → E)
    (l : Fin k → E →L[ℂ] ℂ) :
    minor H b z (combine A s) l = A.det * minor H b z s l := by
  rw [minor, map_combine, samples_combine, Matrix.det_mul]
  rfl

/-- A minor is complex differentiable at each point where all the input vectors are complex
differentiable, by `DifferentiableAt.matrix_det`. -/
theorem minor_differentiable (b : ℕ) {s : Fin k → ℂ → E}
    (ds : ∀ i, DifferentiableAt ℂ (s i) z) (l : Fin k → E →L[ℂ] ℂ) :
    DifferentiableAt ℂ (fun t => minor H b t (fun i => s i t) l) z := by
  apply DifferentiableAt.matrix_det (A := fun t => samples (fun i => flow H b (-t) (s i t)) l)
  exact fun i j => (l j).differentiableAt.comp z
    (flow_differentiable H b differentiableAt_id.neg (ds i))

/-- If the deck difference has zero `b`th power, a minor at order `b` is unchanged by
translating the point by one and the input vectors by time one of the flow. -/
theorem minor_period (hT : (H.rationalDeck.toLinearMap - 1) ^ b = 0)
    (s : Fin k → E) (l : Fin k → E →L[ℂ] ℂ) :
    minor H b (z + 1) (fun i => flow H b 1 (s i)) l = minor H b z s l := by
  have h (i : Fin k) : flow H b (-(z + 1)) (flow H b 1 (s i)) = flow H b (-z) (s i) := by
    rw [← flow_add H hT, show -(z + 1) + 1 = -z by ring]
  simp only [minor, h]

private theorem unit_bound (b : ℕ) {ι : Type*} [Finite ι] (l : ι → E →L[ℂ] ℂ) :
    ∃ (B : ℝ) (n : ℕ), 0 < B ∧ ∀ z : ℂ, z.re ∈ Set.Icc (0 : ℝ) 1 → 1 ≤ z.im →
      ∀ x : E, metricForm H z x x = 1 → ∀ i, ‖l i (flow H b (-z) x)‖ ≤ B * z.im ^ n := by
  let := Fintype.ofFinite ι
  obtain ⟨K, hK, hf⟩ := flow_bound H b
  obtain ⟨M, n, hM, hm⟩ := metric_strip H
  let L := (∑ i, ‖l i‖) + 1
  have hL : 0 < L := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ =>
    norm_nonneg _) zero_lt_one
  refine ⟨L * K * (M + 1), b + n, by positivity, fun z hz hy x hx i => ?_⟩
  have hi : ‖l i‖ ≤ L := (Finset.single_le_sum (f := fun i => ‖l i‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans (le_add_of_nonneg_right zero_le_one)
  have h := hm z hz hy x
  rw [hx, Complex.one_re, mul_one] at h
  have h' : ‖x‖ ≤ (M + 1) * z.im ^ n := by
    nlinarith [one_le_pow₀ hy (n := n), sq_nonneg (‖x‖ - 1)]
  have hpos : 0 < z.im := zero_lt_one.trans_le hy
  refine ((l i).le_opNorm _).trans ((mul_le_mul hi (hf z hz hy x) (norm_nonneg _)
    hL.le).trans ?_)
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h' (by positivity)) hL.le).trans_eq
  rw [pow_add]
  ring

/-- For finitely many functionals, a fixed level, order and frame size, there are a common
positive constant and a nonnegative integer exponent bounding the squared norms of every
untwisted frame minor relative to the flat Gram determinant norm by a power of height times
that constant, for `0 ≤ Re z ≤ 1` and `Im z ≥ 1`. -/
theorem minor_bound (b k : ℕ) {ι : Type*} [Finite ι] (l : ι → E →L[ℂ] ℂ) :
    ∃ (D : ℝ) (n : ℕ), 0 < D ∧ ∀ z : ℂ, z.re ∈ Set.Icc (0 : ℝ) 1 → 1 ≤ z.im →
      ∀ s : Fin k → E, IsFrame (level H p z) s → ∀ a : Fin k → ι,
        ‖minor H b z s (l ∘ a)‖ ^ 2 ≤ D * z.im ^ n * ‖(gram H s).det‖ := by
  obtain ⟨B, n, hb, h⟩ := unit_bound H b l
  let D := ‖rowDet (ι := Fin k)‖ + 1
  have hd : 0 < D := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  refine ⟨(D * B ^ k) ^ 2, n * k * 2, by positivity, fun z hz hy s hs a => ?_⟩
  have hpos : 0 < z.im := zero_lt_one.trans_le hy
  obtain ⟨u, hu, hl⟩ := level_orthonormal H hpos (hs.finrank.trans (Fintype.card_fin k))
  let f := fun i j => l (a j) (flow H b (-z) (u i))
  have hf (i) : ‖f i‖ ≤ B * z.im ^ n := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro j
    have hi : metricForm H z (u i) (u i) = 1 := (hl i i).trans (ite_eq_left rfl)
    exact h z hz hy _ hi _
  have hu' : ‖minor H b z u (l ∘ a)‖ ≤ D * B ^ k * z.im ^ (n * k) := by
    refine (rowDet.le_opNorm f).trans ?_
    rw [pow_mul, mul_assoc, ← mul_pow]
    refine mul_le_mul (le_add_of_nonneg_right zero_le_one)
      ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _) hd.le
    simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => norm_nonneg (f i))
      (fun i _ => hf i)
  obtain ⟨A, _, rfl⟩ := hu.transition hs
  rw [minor_combine, norm_mul, mul_pow, gram_scale, gram_unit H hpos hu hl, mul_one,
    mul_comm _ (‖A.det‖ ^ 2), pow_mul, ← mul_pow (D * B ^ k)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu' 2) (sq_nonneg _)

end MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension
