/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.GaussianB.Variance
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The Gaussian (B) theorem along diagonal dilation paths

Fix an orthonormal basis `b` of a finite-dimensional real inner product space `E`, nonnegative
weights `a`, and real exponents `h`. For a compact, convex, origin-symmetric set `K` of positive
volume, this file proves that

`τ ↦ log ∫_K exp (-Σᵢ aᵢ e^{τ hᵢ} ⟪bᵢ, x⟫²) dx`

is concave on `ℝ` (`MathlibExt.ConvexGeometry.concaveOn_log_integral_exp_neg_diagQuad`). With
`aᵢ = π / s²` this is the logarithm of `sⁿ` times the Gaussian measure `γ_s` of the image of `K`
under the diagonal map `bᵢ ↦ e^{τ hᵢ / 2} bᵢ`, divided by the determinant `e^{τ Σ hᵢ / 2}`, so the
statement is the Gaussian (B) theorem of Cordero-Erausquin, Fradelizi and Maurey along every line
of diagonal matrices.

The second derivative of the logarithm is nonpositive by the variance inequality
`MathlibExt.ConvexGeometry.variance_le_of_parallelogram`. As a consequence
(`MathlibExt.ConvexGeometry.integral_exp_neg_diagQuad_le_of_deriv_zero`), if the derivative vanishes
at `τ = 0`, the integral at every `τ ≥ 0` is at most its value at `0`.

## Main definitions

* `MathlibExt.ConvexGeometry.diagQuad b c x = Σᵢ cᵢ ⟪bᵢ, x⟫²`, the quadratic form that is diagonal
  in the orthonormal basis `b` with coefficients `c`.

## References

* D. Cordero-Erausquin, M. Fradelizi, B. Maurey, *The (B) conjecture for the Gaussian measure of
  dilates of symmetric convex sets and related problems*, J. Funct. Anal. 214 (2004), 410–427.
-/

@[expose] public section

open MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace

namespace MathlibExt.ConvexGeometry

set_option autoImplicit false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]

/-- **Diagonal quadratic form.** For an orthonormal basis `b` and coefficients `c`,
`diagQuad b c x = Σᵢ cᵢ ⟪bᵢ, x⟫²`. -/
noncomputable def diagQuad (b : OrthonormalBasis ι ℝ E) (c : ι → ℝ) (x : E) : ℝ :=
  ∑ i, c i * ⟪b i, x⟫ ^ 2

/-- A diagonal quadratic form is continuous. -/
@[fun_prop]
theorem continuous_diagQuad (b : OrthonormalBasis ι ℝ E) (c : ι → ℝ) :
    Continuous (diagQuad b c) := by
  unfold diagQuad
  fun_prop

/-- A diagonal quadratic form satisfies the parallelogram law. -/
theorem diagQuad_parallelogram (b : OrthonormalBasis ι ℝ E) (c : ι → ℝ) (x y : E) :
    diagQuad b c (x + y) + diagQuad b c (x - y) = 2 * diagQuad b c x + 2 * diagQuad b c y := by
  simp only [diagQuad, inner_add_right, inner_sub_right, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- A diagonal quadratic form with nonnegative coefficients is nonnegative. -/
theorem diagQuad_nonneg (b : OrthonormalBasis ι ℝ E) {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) (x : E) :
    0 ≤ diagQuad b c x :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (sq_nonneg _)

/-- A diagonal quadratic form with nonnegative coefficients is convex. -/
theorem convexOn_diagQuad (b : OrthonormalBasis ι ℝ E) {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) :
    ConvexOn ℝ univ (diagQuad b c) := by
  refine ⟨convex_univ, fun x _ y _ α β hα hβ hαβ => ?_⟩
  obtain rfl : β = 1 - α := by linarith
  simp only [diagQuad, smul_eq_mul, inner_add_right, inner_smul_right, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  nlinarith [mul_nonneg (hc i) (mul_nonneg (mul_nonneg hα hβ) (sq_nonneg (⟪b i, x⟫ - ⟪b i, y⟫)))]

/-- The squared coordinate of `x` in an orthonormal basis is at most `‖x‖²`. -/
private theorem inner_sq_le_norm_sq (b : OrthonormalBasis ι ℝ E) (i : ι) (x : E) :
    ⟪b i, x⟫ ^ 2 ≤ ‖x‖ ^ 2 := by
  have h := abs_real_inner_le_norm (b i) x
  rw [b.orthonormal.1 i, one_mul] at h
  exact sq_le_sq' (by linarith [neg_abs_le ⟪b i, x⟫]) ((le_abs_self _).trans h)

/-- `|diagQuad b c x| ≤ (Σᵢ |cᵢ|) ‖x‖²`. -/
theorem abs_diagQuad_le (b : OrthonormalBasis ι ℝ E) (c : ι → ℝ) (x : E) :
    |diagQuad b c x| ≤ (∑ i, |c i|) * ‖x‖ ^ 2 := by
  unfold diagQuad
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (sq_nonneg ⟪b i, x⟫)]
  exact mul_le_mul_of_nonneg_left (inner_sq_le_norm_sq b i x) (abs_nonneg _)

/-- A uniform bound on `diagQuad b (dᵢ aᵢ e^{τ hᵢ})` for `|τ| ≤ T` and `|dᵢ| ≤ D`. -/
theorem abs_diagQuad_exp_le (b : OrthonormalBasis ι ℝ E) {a h d : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    {D T τ : ℝ} (hD : 0 ≤ D) (hd : ∀ i, |d i| ≤ D) (hτ : |τ| ≤ T) (x : E) :
    |diagQuad b (fun i => d i * (a i * exp (τ * h i))) x| ≤
      D * (∑ i, a i * exp (T * |h i|)) * ‖x‖ ^ 2 := by
  refine (abs_diagQuad_le b _ x).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul, abs_of_nonneg (mul_nonneg (ha i) (exp_pos _).le)]
  have he : exp (τ * h i) ≤ exp (T * |h i|) := exp_le_exp.2 (by
    calc τ * h i ≤ |τ * h i| := le_abs_self _
      _ = |τ| * |h i| := abs_mul _ _
      _ ≤ T * |h i| := mul_le_mul_of_nonneg_right hτ (abs_nonneg _))
  exact mul_le_mul (hd i) (mul_le_mul_of_nonneg_left he (ha i))
    (mul_nonneg (ha i) (exp_pos _).le) hD

/-- The derivative in `τ` of `diagQuad b (dᵢ aᵢ e^{τ hᵢ}) x` is
`diagQuad b (dᵢ hᵢ aᵢ e^{τ hᵢ}) x`. -/
theorem hasDerivAt_diagQuad_exp (b : OrthonormalBasis ι ℝ E) (a h d : ι → ℝ) (x : E) (τ : ℝ) :
    HasDerivAt (fun τ => diagQuad b (fun i => d i * (a i * exp (τ * h i))) x)
      (diagQuad b (fun i => d i * h i * (a i * exp (τ * h i))) x) τ := by
  unfold diagQuad
  have hi : ∀ i ∈ (Finset.univ : Finset ι),
      HasDerivAt (fun τ => d i * (a i * exp (τ * h i)) * ⟪b i, x⟫ ^ 2)
        (d i * h i * (a i * exp (τ * h i)) * ⟪b i, x⟫ ^ 2) τ := by
    intro i _
    have := ((((hasDerivAt_id' τ).mul_const (h i)).exp.const_mul (a i)).const_mul
      (d i)).mul_const (⟪b i, x⟫ ^ 2)
    convert this using 1
    ring
  exact HasDerivAt.fun_sum hi

/-- The shift identity for diagonal quadratic forms that feeds the variance inequality: with
`z = Σᵢ hᵢ ⟪bᵢ, u⟫ bᵢ`, `q (w + t z) = q w + 2 t (Q ((u + w) / 2) - Q ((u - w) / 2)) + t² R u` for
`q = diagQuad b c`, `Q = diagQuad b (h c)`, `R = diagQuad b (h² c)`. -/
theorem diagQuad_shift (b : OrthonormalBasis ι ℝ E) (c h : ι → ℝ) (u : E) :
    ∃ z : E, ∀ (w : E) (t : ℝ), diagQuad b c (w + t • z) = diagQuad b c w +
      2 * t * (diagQuad b (fun i => h i * c i) ((1 / 2 : ℝ) • (u + w)) -
        diagQuad b (fun i => h i * c i) ((1 / 2 : ℝ) • (u - w))) +
      t ^ 2 * diagQuad b (fun i => h i * h i * c i) u := by
  refine ⟨∑ i, (h i * ⟪b i, u⟫) • b i, fun w t => ?_⟩
  have hz : ∀ j, ⟪b j, ∑ i, (h i * ⟪b i, u⟫) • b i⟫ = h j * ⟪b j, u⟫ :=
    fun j => b.orthonormal.inner_right_fintype _ j
  simp only [diagQuad, inner_add_right, inner_smul_right, inner_sub_right, hz, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **First derivative.** For a compact set `K` and nonnegative weights `a`,
`d/dτ ∫_K exp (-diagQuad b (aᵢ e^{τ hᵢ}) x) dx = -∫_K Q_τ(x) exp (-diagQuad b (aᵢ e^{τ hᵢ}) x) dx`
with `Q_τ = diagQuad b (hᵢ aᵢ e^{τ hᵢ})`. -/
theorem hasDerivAt_integral_exp_neg_diagQuad {K : Set E} (hcomp : IsCompact K)
    (b : OrthonormalBasis ι ℝ E) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (h : ι → ℝ) (τ₀ : ℝ) :
    HasDerivAt (fun τ => ∫ x in K, exp (-diagQuad b (fun i => a i * exp (τ * h i)) x))
      (-∫ x in K, diagQuad b (fun i => h i * (a i * exp (τ₀ * h i))) x *
        exp (-diagQuad b (fun i => a i * exp (τ₀ * h i)) x)) τ₀ := by
  obtain ⟨ρ, hρ⟩ := hcomp.isBounded.exists_norm_le
  set T := |τ₀| + 1 with hT
  set D := 1 + ∑ i, |h i| with hD
  have hD0 : 0 ≤ D := by positivity
  have hDh : ∀ i, |h i| ≤ D := fun i => by
    have := Finset.single_le_sum (fun j _ => abs_nonneg (h j)) (Finset.mem_univ i)
    linarith
  set Cm := ∑ i, a i * exp (T * |h i|) with hCm
  have hτT : ∀ τ ∈ Metric.ball τ₀ 1, |τ| ≤ T := fun τ hτ => by
    rw [Metric.mem_ball, Real.dist_eq] at hτ
    have := abs_sub_abs_le_abs_sub τ τ₀
    linarith
  have hderiv : ∀ (x : E) (τ : ℝ),
      HasDerivAt (fun τ => exp (-diagQuad b (fun i => a i * exp (τ * h i)) x))
        (-(diagQuad b (fun i => h i * (a i * exp (τ * h i))) x *
          exp (-diagQuad b (fun i => a i * exp (τ * h i)) x))) τ := by
    intro x τ
    have h1 := hasDerivAt_diagQuad_exp b a h (fun _ => 1) x τ
    simp only [one_mul] at h1
    have h2 : HasDerivAt (fun τ => -diagQuad b (fun i => a i * exp (τ * h i)) x)
        (-diagQuad b (fun i => h i * (a i * exp (τ * h i))) x) τ := h1.neg
    exact h2.exp.congr_deriv (by ring)
  rw [← integral_neg]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun τ x => exp (-diagQuad b (fun i => a i * exp (τ * h i)) x))
    (F' := fun τ x => -(diagQuad b (fun i => h i * (a i * exp (τ * h i))) x *
      exp (-diagQuad b (fun i => a i * exp (τ * h i)) x)))
    (bound := fun _ => D * Cm * ρ ^ 2)
    (Metric.ball_mem_nhds τ₀ one_pos) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall fun τ => (Continuous.aestronglyMeasurable (by fun_prop))
  · exact ContinuousOn.integrableOn_compact hcomp (Continuous.continuousOn (by fun_prop))
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  · refine ae_restrict_of_forall_mem hcomp.measurableSet fun x hx τ hτ => ?_
    rw [norm_neg, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    have hq0 := diagQuad_nonneg b (fun i => mul_nonneg (ha i) (exp_pos (τ * h i)).le) x
    have he : exp (-diagQuad b (fun i => a i * exp (τ * h i)) x) ≤ 1 :=
      exp_le_one_iff.2 (by linarith)
    have hb := abs_diagQuad_exp_le b (h := h) (d := h) ha hD0 hDh (hτT τ hτ) x
    have hx2 : ‖x‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hρ x hx) 2
    have hCm0 : 0 ≤ Cm := Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (exp_pos _).le
    calc |diagQuad b (fun i => h i * (a i * exp (τ * h i))) x| *
          exp (-diagQuad b (fun i => a i * exp (τ * h i)) x)
        ≤ |diagQuad b (fun i => h i * (a i * exp (τ * h i))) x| * 1 :=
          mul_le_mul_of_nonneg_left he (abs_nonneg _)
      _ ≤ D * Cm * ‖x‖ ^ 2 := by rw [mul_one]; exact hb
      _ ≤ D * Cm * ρ ^ 2 := mul_le_mul_of_nonneg_left hx2 (mul_nonneg hD0 hCm0)
  · exact ContinuousOn.integrableOn_compact hcomp continuous_const.continuousOn
  · exact ae_of_all _ fun x τ _ => hderiv x τ

/-- **Second derivative.** For a compact set `K` and nonnegative weights `a`, the derivative of
`τ ↦ ∫_K Q_τ(x) exp (-q_τ(x)) dx` is `∫_K (R_τ(x) - Q_τ(x)²) exp (-q_τ(x)) dx`, where
`q_τ = diagQuad b (aᵢ e^{τ hᵢ})`, `Q_τ = diagQuad b (hᵢ aᵢ e^{τ hᵢ})` and
`R_τ = diagQuad b (hᵢ² aᵢ e^{τ hᵢ})`. -/
theorem hasDerivAt_integral_diagQuad_mul_exp_neg {K : Set E} (hcomp : IsCompact K)
    (b : OrthonormalBasis ι ℝ E) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (h : ι → ℝ) (τ₀ : ℝ) :
    HasDerivAt (fun τ => ∫ x in K, diagQuad b (fun i => h i * (a i * exp (τ * h i))) x *
        exp (-diagQuad b (fun i => a i * exp (τ * h i)) x))
      (∫ x in K, (diagQuad b (fun i => h i * h i * (a i * exp (τ₀ * h i))) x -
        diagQuad b (fun i => h i * (a i * exp (τ₀ * h i))) x ^ 2) *
        exp (-diagQuad b (fun i => a i * exp (τ₀ * h i)) x)) τ₀ := by
  obtain ⟨ρ, hρ⟩ := hcomp.isBounded.exists_norm_le
  set T := |τ₀| + 1 with hT
  set D := 1 + ∑ i, |h i| with hD
  have hD0 : 0 ≤ D := by positivity
  have hDh : ∀ i, |h i| ≤ D := fun i => by
    have := Finset.single_le_sum (fun j _ => abs_nonneg (h j)) (Finset.mem_univ i)
    linarith
  have hDhh : ∀ i, |h i * h i| ≤ D ^ 2 := fun i => by
    rw [abs_mul, sq]
    exact mul_le_mul (hDh i) (hDh i) (abs_nonneg _) hD0
  set Cm := ∑ i, a i * exp (T * |h i|) with hCm
  have hCm0 : 0 ≤ Cm := Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (exp_pos _).le
  have hτT : ∀ τ ∈ Metric.ball τ₀ 1, |τ| ≤ T := fun τ hτ => by
    rw [Metric.mem_ball, Real.dist_eq] at hτ
    have := abs_sub_abs_le_abs_sub τ τ₀
    linarith
  have hderiv : ∀ (x : E) (τ : ℝ),
      HasDerivAt (fun τ => diagQuad b (fun i => h i * (a i * exp (τ * h i))) x *
          exp (-diagQuad b (fun i => a i * exp (τ * h i)) x))
        ((diagQuad b (fun i => h i * h i * (a i * exp (τ * h i))) x -
          diagQuad b (fun i => h i * (a i * exp (τ * h i))) x ^ 2) *
          exp (-diagQuad b (fun i => a i * exp (τ * h i)) x)) τ := by
    intro x τ
    have h1 := hasDerivAt_diagQuad_exp b a h (fun _ => 1) x τ
    simp only [one_mul] at h1
    have h2 := hasDerivAt_diagQuad_exp b a h h x τ
    have h3 : HasDerivAt (fun τ => -diagQuad b (fun i => a i * exp (τ * h i)) x)
        (-diagQuad b (fun i => h i * (a i * exp (τ * h i))) x) τ := h1.neg
    exact (h2.mul h3.exp).congr_deriv (by ring)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun τ x => diagQuad b (fun i => h i * (a i * exp (τ * h i))) x *
      exp (-diagQuad b (fun i => a i * exp (τ * h i)) x))
    (F' := fun τ x => (diagQuad b (fun i => h i * h i * (a i * exp (τ * h i))) x -
      diagQuad b (fun i => h i * (a i * exp (τ * h i))) x ^ 2) *
      exp (-diagQuad b (fun i => a i * exp (τ * h i)) x))
    (bound := fun _ => D ^ 2 * Cm * ρ ^ 2 + (D * Cm * ρ ^ 2) ^ 2)
    (Metric.ball_mem_nhds τ₀ one_pos) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall fun τ => (Continuous.aestronglyMeasurable (by fun_prop))
  · exact ContinuousOn.integrableOn_compact hcomp (Continuous.continuousOn (by fun_prop))
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  · refine ae_restrict_of_forall_mem hcomp.measurableSet fun x hx τ hτ => ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    have hq0 := diagQuad_nonneg b (fun i => mul_nonneg (ha i) (exp_pos (τ * h i)).le) x
    have he : exp (-diagQuad b (fun i => a i * exp (τ * h i)) x) ≤ 1 :=
      exp_le_one_iff.2 (by linarith)
    have hx2 : ‖x‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hρ x hx) 2
    have hQ := abs_diagQuad_exp_le b (h := h) (d := h) ha hD0 hDh (hτT τ hτ) x
    have hR := abs_diagQuad_exp_le b (h := h) (d := fun i => h i * h i) ha (sq_nonneg D) hDhh
      (hτT τ hτ) x
    have hQ' : |diagQuad b (fun i => h i * (a i * exp (τ * h i))) x| ≤ D * Cm * ρ ^ 2 :=
      hQ.trans (mul_le_mul_of_nonneg_left hx2 (mul_nonneg hD0 hCm0))
    have hR' : |diagQuad b (fun i => h i * h i * (a i * exp (τ * h i))) x| ≤
        D ^ 2 * Cm * ρ ^ 2 :=
      hR.trans (mul_le_mul_of_nonneg_left hx2 (mul_nonneg (sq_nonneg D) hCm0))
    have hQ2 : |diagQuad b (fun i => h i * (a i * exp (τ * h i))) x| ^ 2 ≤
        (D * Cm * ρ ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hQ' 2
    calc |diagQuad b (fun i => h i * h i * (a i * exp (τ * h i))) x -
            diagQuad b (fun i => h i * (a i * exp (τ * h i))) x ^ 2| *
          exp (-diagQuad b (fun i => a i * exp (τ * h i)) x)
        ≤ |diagQuad b (fun i => h i * h i * (a i * exp (τ * h i))) x -
            diagQuad b (fun i => h i * (a i * exp (τ * h i))) x ^ 2| * 1 :=
          mul_le_mul_of_nonneg_left he (abs_nonneg _)
      _ ≤ |diagQuad b (fun i => h i * h i * (a i * exp (τ * h i))) x| +
            |diagQuad b (fun i => h i * (a i * exp (τ * h i))) x| ^ 2 := by
          rw [mul_one]
          exact (abs_sub _ _).trans (le_of_eq (by rw [abs_pow]))
      _ ≤ D ^ 2 * Cm * ρ ^ 2 + (D * Cm * ρ ^ 2) ^ 2 := add_le_add hR' hQ2
  · exact ContinuousOn.integrableOn_compact hcomp continuous_const.continuousOn
  · exact ae_of_all _ fun x τ _ => hderiv x τ

/-- **The logarithmic derivative of the diagonal Gaussian integral.** Let `K` be a compact,
convex, origin-symmetric set of positive volume, `b` an orthonormal basis, `a` nonnegative weights
and `h` real exponents. Write `q_τ = diagQuad b (aᵢ e^{τ hᵢ})` and
`Q_τ = diagQuad b (hᵢ aᵢ e^{τ hᵢ})`, and let `D τ = -(∫_K Q_τ e^{-q_τ}) / ∫_K e^{-q_τ}`. Then

* `0 < ∫_K e^{-q_τ}` for every `τ`;
* `D τ` is the derivative of `τ ↦ log ∫_K e^{-q_τ}` at every `τ`;
* `D` is antitone. -/
theorem antitone_logDeriv_integral_exp_neg_diagQuad {K : Set E} (hconv : Convex ℝ K)
    (hcomp : IsCompact K) (hsymm : ∀ x ∈ K, -x ∈ K) (hpos : volume K ≠ 0)
    (b : OrthonormalBasis ι ℝ E) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (h : ι → ℝ) :
    (∀ τ : ℝ, 0 < ∫ x in K, exp (-diagQuad b (fun i => a i * exp (τ * h i)) x)) ∧
    (∀ τ : ℝ, HasDerivAt
      (fun τ => log (∫ x in K, exp (-diagQuad b (fun i => a i * exp (τ * h i)) x)))
      (-(∫ x in K, diagQuad b (fun i => h i * (a i * exp (τ * h i))) x *
          exp (-diagQuad b (fun i => a i * exp (τ * h i)) x)) /
        ∫ x in K, exp (-diagQuad b (fun i => a i * exp (τ * h i)) x)) τ) ∧
    Antitone (fun τ => -(∫ x in K, diagQuad b (fun i => h i * (a i * exp (τ * h i))) x *
          exp (-diagQuad b (fun i => a i * exp (τ * h i)) x)) /
        ∫ x in K, exp (-diagQuad b (fun i => a i * exp (τ * h i)) x)) := by
  set g : ℝ → ℝ := fun τ => ∫ x in K, exp (-diagQuad b (fun i => a i * exp (τ * h i)) x)
    with hg
  set g1 : ℝ → ℝ := fun τ => ∫ x in K, diagQuad b (fun i => h i * (a i * exp (τ * h i))) x *
    exp (-diagQuad b (fun i => a i * exp (τ * h i)) x) with hg1
  set g2 : ℝ → ℝ := fun τ => ∫ x in K,
    (diagQuad b (fun i => h i * h i * (a i * exp (τ * h i))) x -
      diagQuad b (fun i => h i * (a i * exp (τ * h i))) x ^ 2) *
      exp (-diagQuad b (fun i => a i * exp (τ * h i)) x) with hg2
  have hgd : ∀ τ, HasDerivAt g (-g1 τ) τ :=
    fun τ => hasDerivAt_integral_exp_neg_diagQuad hcomp b ha h τ
  have hg1d : ∀ τ, HasDerivAt g1 (g2 τ) τ :=
    fun τ => hasDerivAt_integral_diagQuad_mul_exp_neg hcomp b ha h τ
  have : NeZero (volume.restrict K) := ⟨fun h0 => hpos (Measure.restrict_eq_zero.1 h0)⟩
  have hgpos : ∀ τ, 0 < g τ := fun τ =>
    integral_exp_pos (ContinuousOn.integrableOn_compact hcomp (Continuous.continuousOn
      (by fun_prop)))
  have hfd : ∀ τ, HasDerivAt (fun τ => -g1 τ / g τ)
      ((-g2 τ * g τ - -g1 τ * -g1 τ) / g τ ^ 2) τ :=
    fun τ => (hg1d τ).neg.div (hgd τ) (hgpos τ).ne'
  refine ⟨hgpos, fun τ => (hgd τ).log (hgpos τ).ne', ?_⟩
  refine antitone_of_deriv_nonpos (fun τ => (hfd τ).differentiableAt) fun τ => ?_
  rw [(hfd τ).deriv]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
  -- the variance inequality at `τ`
  have hc : ∀ i, 0 ≤ a i * exp (τ * h i) := fun i => mul_nonneg (ha i) (exp_pos _).le
  have hV := variance_le_of_parallelogram hconv hcomp hsymm (convexOn_diagQuad b hc)
    (continuous_diagQuad b _) (diagQuad_parallelogram b _) (continuous_diagQuad b
      (fun i => h i * (a i * exp (τ * h i))))
    (continuous_diagQuad b (fun i => h i * h i * (a i * exp (τ * h i))))
    (diagQuad_parallelogram b _) (fun u => diagQuad_shift b (fun i => a i * exp (τ * h i)) h u)
  have hI1 : IntegrableOn (fun x => diagQuad b (fun i => h i * h i * (a i * exp (τ * h i))) x *
      exp (-diagQuad b (fun i => a i * exp (τ * h i)) x)) K :=
    ContinuousOn.integrableOn_compact hcomp (Continuous.continuousOn (by fun_prop))
  have hI2 : IntegrableOn (fun x => diagQuad b (fun i => h i * (a i * exp (τ * h i))) x ^ 2 *
      exp (-diagQuad b (fun i => a i * exp (τ * h i)) x)) K :=
    ContinuousOn.integrableOn_compact hcomp (Continuous.continuousOn (by fun_prop))
  have hg2e : g2 τ = (∫ x in K, diagQuad b (fun i => h i * h i * (a i * exp (τ * h i))) x *
      exp (-diagQuad b (fun i => a i * exp (τ * h i)) x)) -
      ∫ x in K, diagQuad b (fun i => h i * (a i * exp (τ * h i))) x ^ 2 *
        exp (-diagQuad b (fun i => a i * exp (τ * h i)) x) := by
    simp only [hg2]
    rw [← integral_sub hI1 hI2]
    congr 1; ext x; ring
  rw [hg2e]
  simp only [hg, hg1] at hV ⊢
  nlinarith [hV]

/-- **The Gaussian (B) theorem along a diagonal line** (Cordero-Erausquin–Fradelizi–Maurey). For a
compact, convex, origin-symmetric set `K` of positive volume, an orthonormal basis `b`,
nonnegative weights `a` and real exponents `h`, the function
`τ ↦ log ∫_K exp (-Σᵢ aᵢ e^{τ hᵢ} ⟪bᵢ, x⟫²) dx` is concave on `ℝ`. -/
theorem concaveOn_log_integral_exp_neg_diagQuad {K : Set E} (hconv : Convex ℝ K)
    (hcomp : IsCompact K) (hsymm : ∀ x ∈ K, -x ∈ K) (hpos : volume K ≠ 0)
    (b : OrthonormalBasis ι ℝ E) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (h : ι → ℝ) :
    ConcaveOn ℝ univ
      (fun τ => log (∫ x in K, exp (-diagQuad b (fun i => a i * exp (τ * h i)) x))) := by
  obtain ⟨-, hd, hanti⟩ :=
    antitone_logDeriv_integral_exp_neg_diagQuad hconv hcomp hsymm hpos b ha h
  refine Antitone.concaveOn_univ_of_deriv (fun τ => (hd τ).differentiableAt) ?_
  have : deriv (fun τ => log (∫ x in K, exp (-diagQuad b (fun i => a i * exp (τ * h i)) x))) =
      fun τ => -(∫ x in K, diagQuad b (fun i => h i * (a i * exp (τ * h i))) x *
          exp (-diagQuad b (fun i => a i * exp (τ * h i)) x)) /
        ∫ x in K, exp (-diagQuad b (fun i => a i * exp (τ * h i)) x) :=
    funext fun τ => (hd τ).deriv
  rw [this]
  exact hanti

/-- **The Gaussian (B) theorem for diagonal matrices** (Cordero-Erausquin–Fradelizi–Maurey). For a
compact, convex, origin-symmetric set `K` of positive volume, an orthonormal basis `b` and
nonnegative weights `a`, the function `t ↦ log ∫_K exp (-Σᵢ aᵢ e^{tᵢ} ⟪bᵢ, x⟫²) dx` is concave on
`ι → ℝ`. With `aᵢ = π / s²` and `tᵢ = 2 Mᵢ`, the integral is `sⁿ e^{-Σᵢ Mᵢ}` times the Gaussian
measure `γ_s` of the image of `K` under the diagonal map `bᵢ ↦ e^{Mᵢ} bᵢ`. -/
theorem concaveOn_log_integral_exp_neg_diagQuad_pi {K : Set E} (hconv : Convex ℝ K)
    (hcomp : IsCompact K) (hsymm : ∀ x ∈ K, -x ∈ K) (hpos : volume K ≠ 0)
    (b : OrthonormalBasis ι ℝ E) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) :
    ConcaveOn ℝ univ
      (fun t : ι → ℝ => log (∫ x in K, exp (-diagQuad b (fun i => a i * exp (t i)) x))) := by
  refine ⟨convex_univ, fun s _ t _ α β hα hβ hαβ => ?_⟩
  set F : (ι → ℝ) → ℝ :=
    fun t => log (∫ x in K, exp (-diagQuad b (fun i => a i * exp (t i)) x)) with hF
  have hc := (concaveOn_log_integral_exp_neg_diagQuad hconv hcomp hsymm hpos b
    (a := fun i => a i * exp (t i)) (fun i => mul_nonneg (ha i) (exp_pos _).le)
    (fun i => s i - t i)).2 (mem_univ (1 : ℝ)) (mem_univ (0 : ℝ)) hα hβ hαβ
  have key : ∀ τ : ℝ, log (∫ x in K,
      exp (-diagQuad b (fun i => a i * exp (t i) * exp (τ * (s i - t i))) x)) =
      F (t + τ • (s - t)) := fun τ => by
    simp only [hF, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_assoc, ← exp_add]
  have hc' : α • F (t + (1 : ℝ) • (s - t)) + β • F (t + (0 : ℝ) • (s - t)) ≤
      F (t + (α • (1 : ℝ) + β • (0 : ℝ)) • (s - t)) := by
    rw [← key, ← key, ← key]
    exact hc
  have h1 : t + (1 : ℝ) • (s - t) = s := by
    funext i
    simp
  have h0 : t + (0 : ℝ) • (s - t) = t := by simp
  have hm : t + (α • (1 : ℝ) + β • (0 : ℝ)) • (s - t) = α • s + β • t := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    obtain rfl : β = 1 - α := by linarith
    ring
  rw [h1, h0, hm] at hc'
  exact hc'

/-- **Maximality at a critical point.** Let `K` be a compact, convex, origin-symmetric set of
positive volume, `b` an orthonormal basis, `a` nonnegative weights and `h` real exponents. If
`∫_K diagQuad b (hᵢ aᵢ) x · exp (-diagQuad b a x) dx = 0`, then for every `τ ≥ 0`,
`∫_K exp (-Σᵢ aᵢ e^{τ hᵢ} ⟪bᵢ, x⟫²) dx ≤ ∫_K exp (-Σᵢ aᵢ ⟪bᵢ, x⟫²) dx`. -/
theorem integral_exp_neg_diagQuad_le_of_deriv_zero {K : Set E} (hconv : Convex ℝ K)
    (hcomp : IsCompact K) (hsymm : ∀ x ∈ K, -x ∈ K) (hpos : volume K ≠ 0)
    (b : OrthonormalBasis ι ℝ E) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (h : ι → ℝ)
    (h0 : ∫ x in K, diagQuad b (fun i => h i * a i) x * exp (-diagQuad b a x) = 0)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    ∫ x in K, exp (-diagQuad b (fun i => a i * exp (τ * h i)) x) ≤
      ∫ x in K, exp (-diagQuad b a x) := by
  obtain ⟨hgpos, hd, hanti⟩ :=
    antitone_logDeriv_integral_exp_neg_diagQuad hconv hcomp hsymm hpos b ha h
  have hf0 : -(∫ x in K, diagQuad b (fun i => h i * (a i * exp (0 * h i))) x *
      exp (-diagQuad b (fun i => a i * exp (0 * h i)) x)) /
      (∫ x in K, exp (-diagQuad b (fun i => a i * exp (0 * h i)) x)) = 0 := by
    simp only [zero_mul, exp_zero, mul_one]
    rw [h0, neg_zero, zero_div]
  have hmono : AntitoneOn
      (fun τ => log (∫ x in K, exp (-diagQuad b (fun i => a i * exp (τ * h i)) x)))
      (Icc 0 τ) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 τ)
      (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => (hd s).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [(hd s).deriv, ← hf0]
    rw [interior_Icc] at hs
    exact hanti hs.1.le
  have hle := hmono (left_mem_Icc.2 hτ) (right_mem_Icc.2 hτ) hτ
  simp only at hle
  have h0' : (fun i => a i * exp (0 * h i)) = a := by
    funext i; simp
  rw [h0'] at hle
  have hpos0 := hgpos 0
  rw [h0'] at hpos0
  exact (log_le_log_iff (hgpos τ) hpos0).1 hle

end MathlibExt.ConvexGeometry
