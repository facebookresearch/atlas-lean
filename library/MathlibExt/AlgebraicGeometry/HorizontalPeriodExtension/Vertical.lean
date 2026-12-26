/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.Disk
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Vertical variation of the Hodge metric

We test the trace pairing against a rank-one operator and apply the disk
estimate. This bounds the derivative of the squared length of a fixed vector
along a vertical line.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension

open CategoryTheory
open MathlibExt.Geometry.RationalHodgeStructures
open MathlibExt.Geometry.LimitingHodgeStructures

local notation "dz" => wirtinger (-Complex.I)
local notation "db" => wirtinger Complex.I

variable {V : ModuleCat.{0} ℚ} {C : RationalComplexification V}
  {r : ℕ} {e : C.complexSpace ≃ₗ[ℂ] EuclideanSpace ℂ (Fin r)} {w : ℤ}
  (H : PolarizedPeriodVariation C e w)

local notation "E" => EuclideanSpace ℂ (Fin r)

variable {z : ℂ} {p q : ℤ} {x y : EuclideanSpace ℂ (Fin r)}

/-- Nonnegativity of squared Hodge length at positive height, including the zero vector. -/
theorem metricForm_nonneg (hz : 0 < z.im) (x : E) : 0 ≤ (metricForm H z x x).re := by
  by_cases hx : x = 0
  · simp [hx]
  exact (metricForm_pos H hz hx).le

/-- The Hodge pairing of a vector with its image under the lowering operator
at positive height is bounded by squared length times the square root of the density. -/
theorem lowering_bound (hz : 0 < z.im) (x : E) :
    ‖metricForm H z x (dz (grading H) z x)‖ ≤
      (metricForm H z x x).re * Real.sqrt (density H z).re := by
  let L := ((metricForm H z x).smulRight x).toContinuousLinearMap
  have sym (u v : E) : metricForm H z (L u) v = metricForm H z u (L v) := by
    change metricForm H z (metricForm H z x u • x) v = metricForm H z u (metricForm H z x v • x)
    rw [map_smulₛₗ, LinearMap.smul_apply, map_smul, starRingEnd_apply,
      metricForm_star H hz, smul_eq_mul, smul_eq_mul, mul_comm]
  have tr (A : E →L[ℂ] E) : opTrace (L * A) = metricForm H z x (A x) :=
    LinearMap.trace_smulRight ((metricForm H z x).comp A.toLinearMap) x
  obtain ⟨b, hb⟩ := metric_basis _ (metricForm_star H hz) (fun _ hx => metricForm_pos H hz hx)
  have adj (u v : E) : metricForm H z (dz (grading H) z u) v =
      metricForm H z u ((-db (grading H) z) v) := by
    rw [neg_apply, map_neg, (metric_derivatives H hz u v).1]
  have h := trace_cauchy (matrixIn b L) (matrixIn b (dz (grading H) z))
  rw [matrixIn_star (metricForm_star H hz) hb sym, matrixIn_star (metricForm_star H hz) hb adj,
    ← map_mul (matrixIn b), ← map_mul (matrixIn b), ← map_mul (matrixIn b),
    ← opTrace_matrix, ← opTrace_matrix, ← opTrace_matrix,
    tr, tr, neg_mul, map_neg] at h
  have hi : (metricForm H z x x).im = 0 := Complex.conj_eq_iff_im.mp (metricForm_star H hz x x)
  have he : (metricForm H z x (L x)).re = (metricForm H z x x).re ^ 2 := by
    change (metricForm H z x (metricForm H z x x • x)).re = _
    rw [map_smul, smul_eq_mul, Complex.mul_re, hi]
    ring
  rw [he] at h
  exact le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt (density_curvature H hz).2.1]; exact h)
    (mul_nonneg (metricForm_nonneg H hz x) (Real.sqrt_nonneg _))

/-- The holomorphic derivative of the squared Hodge length of a fixed vector on
the upper half-plane is minus twice its pairing with its lowered image. -/
theorem metric_wirtinger (hz : 0 < z.im) (x : E) :
    dz (fun t => metricForm H t x x) z = -2 * metricForm H z x (dz (grading H) z x) := by
  have h : dz (grading H) z * parity H z = -(parity H z * dz (grading H) z) := by
    apply ext_pieces H hz
    intro p v hv
    unfold parity
    rw [mul_apply_eq_comp, neg_apply, mul_apply_eq_comp, diagonal_action H hz hv,
      map_smul, diagonal_action H hz (grading_shift H hz hv).1, zpow_sub₀ (by simp), zpow_one,
      div_neg, div_one, neg_smul, neg_neg]
  let F := (flatForm H x).toContinuousLinearMap
  let ev := ContinuousLinearMap.apply ℂ E x
  have dp : ContDiffAt ℝ 3 (parity H) z := diagonal_smooth H hz _
  have he := wirtinger_linear (-Complex.I) (F.comp ev) (dp.differentiableAt (by decide))
  change dz (fun t => metricForm H t x x) z = flatForm H x (dz (parity H) z x) at he
  rw [he, (parity_derivatives H hz).1, h, smul_apply, neg_apply, map_smul, map_neg,
    smul_eq_mul, mul_neg, neg_mul]
  rfl

/-- For a real differentiable function that takes real values near the point,
the vertical derivative has norm at most twice the norm of the holomorphic derivative. -/
theorem vertical_bound {f : ℂ → ℂ} (df : DifferentiableAt ℝ f z)
    (hr : ∀ᶠ t in nhds z, (f t).im = 0) :
    ‖fderiv ℝ f z Complex.I‖ ≤ 2 * ‖dz f z‖ := by
  have h : fderiv ℝ f z Complex.I = Complex.I * (dz f z - db f z) := by
    simp only [wirtinger, smul_eq_mul]
    linear_combination (fderiv ℝ f z Complex.I) * Complex.I_sq
  rw [h, norm_mul, Complex.norm_I, one_mul]
  apply (norm_sub_le _ _).trans
  rw [wirtinger_real df hr, norm_star, two_mul]

/-- Derivative estimate for squared Hodge length along each vertical line at
positive height. -/
theorem metric_vertical (x : E) (a : ℝ) {y : ℝ} (hy : 0 < y) :
    ∃ d : ℝ, HasDerivAt (fun t : ℝ => (metricForm H (a + t * Complex.I) x x).re) d y ∧
      y * |d| ≤ 4 * Real.sqrt (8 * gradingConstant H) *
        (metricForm H (a + y * Complex.I) x x).re := by
  let z := (a : ℂ) + y * Complex.I
  have he : z.im = y := by simp [z]
  have hz : 0 < z.im := he.symm ▸ hy
  let f := fun t => metricForm H t x x
  have dp : ContDiffAt ℝ 3 (parity H) z := diagonal_smooth H hz _
  have df : DifferentiableAt ℝ f z :=
    (((flatForm H x).toContinuousLinearMap.comp
      (ContinuousLinearMap.apply ℂ E x)).restrictScalars ℝ).differentiableAt.comp z
        (dp.differentiableAt (by decide))
  have dg : HasDerivAt (fun t : ℝ => (a : ℂ) + t * Complex.I) Complex.I y := by
    simpa using (Complex.ofRealCLM.hasDerivAt.mul_const Complex.I).const_add (a : ℂ)
  have dfg := df.hasFDerivAt.comp_hasDerivAt y dg
  have dreal := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y dfg
  refine ⟨(fderiv ℝ f z Complex.I).re, dreal, ?_⟩
  have hr : ∀ᶠ t in nhds z, (f t).im = 0 := by
    filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz)]
      with t ht using Complex.conj_eq_iff_im.mp (metricForm_star H ht x x)
  have hu := Real.sqrt_le_sqrt (density_bound H hz)
  have hk := gradingConstant_pos H
  rw [he, Real.sqrt_div (by positivity), Real.sqrt_sq hy.le] at hu
  have hv := (Complex.abs_re_le_norm _).trans (vertical_bound df hr)
  unfold f at hv
  rw [metric_wirtinger H hz, norm_mul, norm_neg, Complex.norm_ofNat] at hv
  have hb := (lowering_bound H hz x).trans
    (mul_le_mul_of_nonneg_left hu (metricForm_nonneg H hz x))
  refine (mul_le_mul_of_nonneg_left (hv.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by norm_num)) (by norm_num)))
      hy.le).trans ?_
  change _ ≤ 4 * _ * (metricForm H z x x).re
  apply le_of_eq
  field_simp
  ring

/-- Along every vertical ray, squared Hodge length at height one is at most
squared length at height `y ≥ 1` times a common power of `y`. -/
theorem metric_along_ray :
    ∃ N : ℕ, ∀ (x : E) (a y : ℝ), 1 ≤ y →
      (metricForm H (a + Complex.I) x x).re ≤
        y ^ N * (metricForm H (a + y * Complex.I) x x).re := by
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * Real.sqrt (8 * gradingConstant H))
  refine ⟨n + 1, fun x a y hy => ?_⟩
  let f := fun t : ℝ => (metricForm H (a + t * Complex.I) x x).re
  let F := fun t => t ^ (n + 1) * f t
  have d (t : ℝ) (ht : t ∈ Set.Ioi (0 : ℝ)) :
      DifferentiableAt ℝ F t ∧ 0 ≤ deriv F t := by
    change 0 < t at ht
    obtain ⟨u, du, hu⟩ := metric_vertical H x a ht
    change HasDerivAt f u t at du
    have hF := ((hasDerivAt_id' t).fun_pow (n + 1)).fun_mul du
    change _ ≤ _ * f t at hu
    refine ⟨hF.differentiableAt, ?_⟩
    have hf : 0 ≤ f t := metricForm_nonneg H (by simpa) x
    have he : 0 ≤ ((n : ℝ) + 1) * f t + t * u := by
      have hle := mul_le_mul_of_nonneg_right hn.le hf
      linarith only [hu, hle, hf, mul_le_mul_of_nonneg_left (neg_le_abs u) ht.le]
    unfold F
    rw [hF.deriv, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
    exact (mul_nonneg (pow_nonneg ht.le n) he).trans_eq (by ring)
  have mono : MonotoneOn F (Set.Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi _)
      (fun t ht => (d t ht).1.continuousAt.continuousWithinAt)
      (fun t ht => (d t (interior_subset ht)).1.differentiableWithinAt)
      (fun t ht => (d t (interior_subset ht)).2)
  simpa [F, f] using mono (show (1 : ℝ) ∈ Set.Ioi (0 : ℝ) from zero_lt_one)
    (lt_of_lt_of_le zero_lt_one hy : 0 < y) hy

private theorem height_one : ∃ K : ℝ, 0 < K ∧
    ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ x : E, ‖x‖ ^ 2 ≤ K * (metricForm H (a + Complex.I) x x).re := by
  let f := fun t : ℝ × E => (metricForm H (t.1 + Complex.I) t.2 t.2).re
  let S := Set.Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : E) 1
  have hs : IsCompact S := isCompact_Icc.prod (isCompact_sphere _ _)
  have hp (t) (ht : t ∈ S) : 0 < f t := by
    refine metricForm_pos H (by simp) ?_
    have h : ‖t.2‖ = 1 := mem_sphere_zero_iff_norm.mp ht.2
    exact norm_ne_zero_iff.mp (by rw [h]; norm_num)
  have hc : ContinuousOn (fun t => (f t)⁻¹) S := by
    intro t ht
    have hz : 0 < ((t.1 : ℂ) + Complex.I).im := by simp
    have dp : ContDiffAt ℝ 3 (parity H) (t.1 + Complex.I) := diagonal_smooth H hz _
    have cp : ContinuousAt (fun u : ℝ × E => parity H (u.1 + Complex.I)) t :=
      dp.continuousAt.comp (f := fun u : ℝ × E => (u.1 : ℂ) + Complex.I)
        (by fun_prop)
    have cf : ContinuousAt f t :=
      Complex.continuous_re.continuousAt.comp
        (((flatFamily H).continuous_of_finiteDimensional.continuousAt.comp
          continuousAt_snd).clm_apply (cp.clm_apply continuousAt_snd))
    exact (cf.inv₀ (hp t ht).ne').continuousWithinAt
  obtain ⟨K, hK⟩ := hs.exists_bound_of_continuousOn hc
  refine ⟨max 1 K, lt_max_of_lt_left zero_lt_one, fun a ha x => ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  let u := (‖x‖ : ℂ)⁻¹ • x
  have ht : (a, u) ∈ S := ⟨ha, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx)⟩
  have he : 1 ≤ max 1 K * f (a, u) := by
    rw [← div_le_iff₀ (hp _ ht), one_div]
    exact (le_abs_self _).trans ((hK _ ht).trans (le_max_right _ _))
  have hu : (‖x‖ : ℂ) • u = x := smul_inv_smul₀ (by simpa using hx) x
  have eq : (metricForm H (a + Complex.I) x x).re = ‖x‖ ^ 2 * f (a, u) := by
    calc
      _ = (metricForm H (a + Complex.I) ((‖x‖ : ℂ) • u) ((‖x‖ : ℂ) • u)).re := by rw [hu]
      _ = _ := by
        rw [map_smulₛₗ (metricForm H (a + Complex.I)), LinearMap.smul_apply,
          map_smul (metricForm H (a + Complex.I) u), starRingEnd_apply, Complex.star_def,
          Complex.conj_ofReal, smul_eq_mul, smul_eq_mul, Complex.mul_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_mul, sub_zero, sub_zero,
          sq, mul_assoc]
  rw [eq, mul_left_comm]
  exact le_mul_of_one_le_right (sq_nonneg _) he

/-- For `0 ≤ Re z ≤ 1` and `y = Im z ≥ 1`, the squared fixed norm of each vector is at most a
common positive constant times a nonnegative integer power of `y` times its squared Hodge
length. -/
theorem metric_strip : ∃ (K : ℝ) (N : ℕ), 0 < K ∧
    ∀ z : ℂ, z.re ∈ Set.Icc (0 : ℝ) 1 → 1 ≤ z.im →
    ∀ x : E, ‖x‖ ^ 2 ≤ K * z.im ^ N * (metricForm H z x x).re := by
  obtain ⟨K, hk, h₁⟩ := height_one H
  obtain ⟨N, hN⟩ := metric_along_ray H
  refine ⟨K, N, hk, fun z hz hy x => (h₁ z.re hz x).trans ?_⟩
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hk.le
  simpa only [Complex.re_add_im] using hN x z.re z.im hy

end MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension
