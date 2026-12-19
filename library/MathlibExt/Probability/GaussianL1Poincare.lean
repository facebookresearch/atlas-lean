/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.EMetricSpace.Lipschitz
import MathlibExt.NumberTheory.ReverseMinkowski.GaussianWeight
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.Module

/-!
# The Gaussian `L¹`-Poincaré inequality

Let `γ` be the Gaussian measure with density `exp (-π ‖x‖²)` on a finite-dimensional real inner
product space `E`. For every Lipschitz function `f : E → ℝ`,

`∫ |f - ∫ f dγ| dγ ≤ (1/2) ∫ ‖Df‖ dγ`,

with a constant that does not depend on the dimension.

## Proof

This is the rotation argument of Maurey and Pisier, as in the reference below
(not read; unverified). Let `X, Y` be independent with law `γ` and put
`Z_θ = sin θ • X + cos θ • Y`, `W_θ = cos θ • X - sin θ • Y`; the pair `(Z_θ, W_θ)` again has law
`γ ⊗ γ`, because the density of `γ ⊗ γ` and Lebesgue measure on `E × E` are invariant under this
rotation. Splitting `[0, π/2]` into `N` steps of length `h` and telescoping gives
`E |f X - f Y| ≤ N · E |f (cos h • Z + sin h • W) - f Z|`; letting `N → ∞` (dominated convergence,
Rademacher's theorem) gives `E |f X - f Y| ≤ (π/2) E |Df(Z) W|`, and `E |ℓ W| = ‖ℓ‖ / π` for a
linear form `ℓ`. Jensen's inequality gives `E |f X - E f| ≤ E |f X - f Y|`.

## Main results

* `MathlibExt.GaussianMeasure.integral_abs_sub_integral_le`: the `L¹`-Poincaré inequality.

## References

* G. Pisier, *Probabilistic methods in the geometry of Banach spaces*, Probability and Analysis
  (Varenna, 1985), Lecture Notes in Math. 1206, Springer, 1986, 167–241 (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.GaussianMeasure

set_option autoImplicit false

open MeasureTheory Real Filter Topology Set
open scoped RealInnerProductSpace NNReal

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Gaussian density `exp (-π ‖x‖²)`.

Source: defined here. -/
private noncomputable def gd (x : E) : ℝ := rexp (-π * ‖x‖ ^ 2)

/-- The product Gaussian density on `E × E`.

Source: defined here. -/
private noncomputable def gd2 (p : E × E) : ℝ := gd p.1 * gd p.2

omit [NormedSpace ℝ E] in
private lemma gd_pos (x : E) : 0 < gd x := exp_pos _

omit [NormedSpace ℝ E] in
private lemma gd2_pos (p : E × E) : 0 < gd2 p := mul_pos (gd_pos _) (gd_pos _)

omit [NormedSpace ℝ E] in
private lemma continuous_gd : Continuous (gd : E → ℝ) := by
  unfold gd; fun_prop

omit [NormedSpace ℝ E] in
private lemma continuous_gd2 : Continuous (gd2 : E × E → ℝ) :=
  (continuous_gd.comp continuous_fst).mul (continuous_gd.comp continuous_snd)

omit [NormedSpace ℝ E] in
private lemma norm_mul_gd_le (x : E) : ‖x‖ * gd x ≤ rexp (-(π / 2) * ‖x‖ ^ 2) := by
  have h1 : ‖x‖ ≤ rexp (π / 2 * ‖x‖ ^ 2) := by
    have := Real.add_one_le_exp (π / 2 * ‖x‖ ^ 2)
    nlinarith [sq_nonneg (‖x‖ - 1), Real.two_le_pi, sq_nonneg ‖x‖]
  calc ‖x‖ * gd x ≤ rexp (π / 2 * ‖x‖ ^ 2) * gd x :=
        mul_le_mul_of_nonneg_right h1 (gd_pos x).le
    _ = rexp (-(π / 2) * ‖x‖ ^ 2) := by
        unfold gd; rw [← exp_add]; congr 1; ring

/-- The rotation `(x, y) ↦ (sin θ • x + cos θ • y, cos θ • x - sin θ • y)` of `E × E`.

Source: defined here. -/
private noncomputable def rot (θ : ℝ) (p : E × E) : E × E :=
  (sin θ • p.1 + cos θ • p.2, cos θ • p.1 - sin θ • p.2)

private lemma rot_rot (θ : ℝ) (p : E × E) : rot θ (rot θ p) = p := by
  obtain ⟨a, b⟩ := p
  simp only [rot, Prod.mk.injEq]
  constructor
  · have : sin θ • (sin θ • a + cos θ • b) + cos θ • (cos θ • a - sin θ • b) =
        (sin θ ^ 2 + cos θ ^ 2) • a := by module
    rw [this, sin_sq_add_cos_sq, one_smul]
  · have : cos θ • (sin θ • a + cos θ • b) - sin θ • (cos θ • a - sin θ • b) =
        (sin θ ^ 2 + cos θ ^ 2) • b := by module
    rw [this, sin_sq_add_cos_sq, one_smul]

private lemma continuous_rot (θ : ℝ) : Continuous (rot θ : E × E → E × E) := by
  unfold rot; fun_prop

private lemma rot_add_fst (θ h : ℝ) (p : E × E) :
    (rot (θ + h) p).1 = cos h • (rot θ p).1 + sin h • (rot θ p).2 := by
  simp only [rot, sin_add, cos_add]
  module

private lemma norm_smul_add_smul_le {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (x y : E) :
    ‖a • x + b • y‖ ≤ ‖x‖ + ‖y‖ :=
  calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
    _ = |a| * ‖x‖ + |b| * ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ ‖x‖ + ‖y‖ := add_le_add (mul_le_of_le_one_left (norm_nonneg _) ha)
        (mul_le_of_le_one_left (norm_nonneg _) hb)

private lemma norm_rot_fst_le (θ : ℝ) (p : E × E) : ‖(rot θ p).1‖ ≤ ‖p.1‖ + ‖p.2‖ :=
  norm_smul_add_smul_le (abs_sin_le_one θ) (abs_cos_le_one θ) _ _

omit [NormedSpace ℝ E] in
private lemma abs_le_of_lipschitz {f : E → ℝ} {C : ℝ≥0} (hf : LipschitzWith C f) (x : E) :
    |f x| ≤ |f 0| + C * ‖x‖ := by
  have h1 := hf.dist_le_mul x 0
  rw [Real.dist_eq, dist_zero_right] at h1
  have h2 := abs_sub_abs_le_abs_sub (f x) (f 0)
  linarith

/-- The difference quotient along `t ↦ cos t • z + sin t • w` tends to `|Df(z) w|`. -/
private lemma tendsto_slope {f : E → ℝ} {z w : E} (hd : DifferentiableAt ℝ f z) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * |f (cos t • z + sin t • w) - f z|) (𝓝[>] 0)
      (𝓝 |fderiv ℝ f z w|) := by
  have hc : HasDerivAt (fun t : ℝ ↦ cos t • z + sin t • w) w 0 := by
    have := ((hasDerivAt_cos 0).smul_const z).add ((hasDerivAt_sin 0).smul_const w)
    simp only [sin_zero, cos_zero, neg_zero, zero_smul, one_smul, zero_add] at this
    exact this
  have hfz : HasFDerivAt f (fderiv ℝ f z) ((fun t : ℝ ↦ cos t • z + sin t • w) 0) := by
    simpa using hd.hasFDerivAt
  have hg := hfz.comp_hasDerivAt 0 hc
  rw [hasDerivAt_iff_tendsto_slope_zero] at hg
  have h2 := (continuous_abs.tendsto _).comp
    (hg.mono_left (nhdsWithin_mono 0 (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun t (ht : 0 < t) ↦ ht.ne')))
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp [abs_mul, abs_of_pos ht]

private lemma slope_bound {f : E → ℝ} {C : ℝ≥0} (hf : LipschitzWith C f) {t : ℝ} (ht : 0 < t)
    (ht2 : t ≤ 2) (z w : E) :
    t⁻¹ * |f (cos t • z + sin t • w) - f z| ≤ C * (‖z‖ + ‖w‖) := by
  have h1 := hf.dist_le_mul (cos t • z + sin t • w) z
  rw [Real.dist_eq, dist_eq_norm] at h1
  have h2 : cos t • z + sin t • w - z = (cos t - 1) • z + sin t • w := by module
  rw [h2] at h1
  have hc : |cos t - 1| ≤ t := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith [cos_le_one t])]
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := t)]
  have hs : |sin t| ≤ t := by simpa [abs_of_pos ht] using Real.abs_sin_le_abs (x := t)
  have h3 : ‖(cos t - 1) • z + sin t • w‖ ≤ t * (‖z‖ + ‖w‖) :=
    calc _ ≤ ‖(cos t - 1) • z‖ + ‖sin t • w‖ := norm_add_le _ _
      _ = |cos t - 1| * ‖z‖ + |sin t| * ‖w‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ t * ‖z‖ + t * ‖w‖ := add_le_add (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
      _ = t * (‖z‖ + ‖w‖) := by ring
  rw [inv_mul_le_iff₀ ht]
  calc |f (cos t • z + sin t • w) - f z| ≤ C * ‖(cos t - 1) • z + sin t • w‖ := h1
    _ ≤ C * (t * (‖z‖ + ‖w‖)) := mul_le_mul_of_nonneg_left h3 C.2
    _ = t * (C * (‖z‖ + ‖w‖)) := by ring

end Normed

section Inner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma norm_rot_sq (θ : ℝ) (a b : E) :
    ‖sin θ • a + cos θ • b‖ ^ 2 + ‖cos θ • a - sin θ • b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real]
  simp only [norm_smul, real_inner_smul_left, real_inner_smul_right, Real.norm_eq_abs, mul_pow,
    sq_abs]
  linear_combination (‖a‖ ^ 2 + ‖b‖ ^ 2) * sin_sq_add_cos_sq θ

private lemma gd2_rot (θ : ℝ) (p : E × E) : gd2 (rot θ p) = gd2 p := by
  simp only [gd2, gd, rot, ← exp_add]
  congr 1
  linear_combination -π * norm_rot_sq θ p.1 p.2

/-- The rotation `rot θ` as a linear map of `WithLp 2 (E × E)`.

Source: defined here. -/
private noncomputable def rotLp (θ : ℝ) : WithLp 2 (E × E) →ₗ[ℝ] WithLp 2 (E × E) :=
  (WithLp.linearEquiv 2 ℝ (E × E)).symm.toLinearMap ∘ₗ
    ((sin θ • LinearMap.fst ℝ E E + cos θ • LinearMap.snd ℝ E E).prod
      (cos θ • LinearMap.fst ℝ E E - sin θ • LinearMap.snd ℝ E E)) ∘ₗ
    (WithLp.linearEquiv 2 ℝ (E × E)).toLinearMap

private lemma rotLp_apply (θ : ℝ) (x : WithLp 2 (E × E)) :
    rotLp θ x = WithLp.toLp 2 (rot θ (WithLp.ofLp x)) := rfl

private lemma norm_rotLp (θ : ℝ) (x : WithLp 2 (E × E)) : ‖rotLp θ x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
    WithLp.prod_norm_sq_eq_of_L2, rotLp_apply]
  exact norm_rot_sq θ x.fst x.snd

variable [FiniteDimensional ℝ E]

/-- The rotation `rot θ` as a linear isometry equivalence of `WithLp 2 (E × E)`.

Source: defined here. -/
private noncomputable def rotLI (θ : ℝ) : WithLp 2 (E × E) ≃ₗᵢ[ℝ] WithLp 2 (E × E) :=
  LinearIsometry.toLinearIsometryEquiv ⟨rotLp θ, norm_rotLp θ⟩ rfl

variable [MeasurableSpace E] [BorelSpace E]

private lemma measurePreserving_rot (θ : ℝ) : MeasurePreserving (rot θ : E × E → E × E) := by
  have h := (WithLp.volume_preserving_ofLp E E).comp
    ((rotLI θ).measurePreserving.comp (WithLp.volume_preserving_toLp E E))
  convert h using 1
  funext p
  simp only [Function.comp_apply, rotLI, LinearIsometry.coe_toLinearIsometryEquiv,
    LinearIsometry.coe_mk, rotLp_apply, WithLp.ofLp_toLp]

private lemma integral_comp_rot (θ : ℝ) (G : E × E → ℝ) :
    ∫ p, G (rot θ p) = ∫ p, G p := by
  have he : MeasurableEmbedding (rot θ : E × E → E × E) :=
    (Homeomorph.mk ⟨rot θ, rot θ, rot_rot θ, rot_rot θ⟩ (continuous_rot θ)
      (continuous_rot θ)).measurableEmbedding
  exact (measurePreserving_rot θ).integral_comp he G

private lemma integrable_gd : Integrable (gd : E → ℝ) :=
  GeometryOfNumbers.integrable_exp_neg_mul_sq_norm pi_pos

private lemma integral_gd : ∫ x : E, gd x = 1 :=
  GeometryOfNumbers.integral_exp_neg_pi_mul_sq_norm

private lemma integrable_norm_mul_gd : Integrable (fun x : E ↦ ‖x‖ * gd x) := by
  refine (GeometryOfNumbers.integrable_exp_neg_mul_sq_norm (half_pos pi_pos)).mono'
    (continuous_norm.mul continuous_gd).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (gd_pos x).le)]
  exact norm_mul_gd_le x

private lemma integrable_mul_gd {g : E → ℝ} (hg : AEStronglyMeasurable g) {a b : ℝ}
    (h : ∀ x, |g x| ≤ a + b * ‖x‖) : Integrable (fun x ↦ g x * gd x) := by
  refine ((integrable_gd.const_mul a).add (integrable_norm_mul_gd.const_mul b)).mono'
    (hg.mul continuous_gd.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (gd_pos x).le]
  calc |g x| * gd x ≤ (a + b * ‖x‖) * gd x := mul_le_mul_of_nonneg_right (h x) (gd_pos x).le
    _ = a * gd x + b * (‖x‖ * gd x) := by ring

private lemma integrable_mul_gd2 {g : E × E → ℝ} (hg : AEStronglyMeasurable g) {a b : ℝ}
    (h : ∀ p, |g p| ≤ a + b * (‖p.1‖ + ‖p.2‖)) : Integrable (fun p ↦ g p * gd2 p) := by
  have h1 : Integrable (fun p : E × E ↦ gd p.1 * gd p.2) := integrable_gd.mul_prod integrable_gd
  have h2 : Integrable (fun p : E × E ↦ ‖p.1‖ * gd p.1 * gd p.2) :=
    integrable_norm_mul_gd.mul_prod integrable_gd
  have h3 : Integrable (fun p : E × E ↦ gd p.1 * (‖p.2‖ * gd p.2)) :=
    integrable_gd.mul_prod integrable_norm_mul_gd
  refine ((h1.const_mul a).add ((h2.add h3).const_mul b)).mono'
    (hg.mul continuous_gd2.aestronglyMeasurable) (ae_of_all _ fun p ↦ ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (gd2_pos p).le]
  calc |g p| * gd2 p ≤ (a + b * (‖p.1‖ + ‖p.2‖)) * gd2 p :=
        mul_le_mul_of_nonneg_right (h p) (gd2_pos p).le
    _ = _ := by simp only [gd2, Pi.add_apply]; ring

private lemma integrable_lip_diff {f : E → ℝ} {C : ℝ≥0} (hf : LipschitzWith C f)
    {u v : E × E → E} (hu : Continuous u) (hv : Continuous v)
    (hu' : ∀ p, ‖u p‖ ≤ ‖p.1‖ + ‖p.2‖) (hv' : ∀ p, ‖v p‖ ≤ ‖p.1‖ + ‖p.2‖) :
    Integrable (fun p ↦ |f (u p) - f (v p)| * gd2 p) := by
  refine integrable_mul_gd2
    ((hf.continuous.comp hu).sub (hf.continuous.comp hv)).abs.aestronglyMeasurable
    (a := 0) (b := 2 * C) fun p ↦ ?_
  rw [abs_abs]
  have h1 := hf.dist_le_mul (u p) (v p)
  rw [Real.dist_eq, dist_eq_norm] at h1
  have hC : (0 : ℝ) ≤ C := C.2
  calc |f (u p) - f (v p)| ≤ C * ‖u p - v p‖ := h1
    _ ≤ C * (‖u p‖ + ‖v p‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) hC
    _ ≤ C * ((‖p.1‖ + ‖p.2‖) + (‖p.1‖ + ‖p.2‖)) :=
        mul_le_mul_of_nonneg_left (add_le_add (hu' p) (hv' p)) hC
    _ = 0 + 2 * C * (‖p.1‖ + ‖p.2‖) := by ring

/-- Jensen: `∫ |f - ∫ f dγ| dγ ≤ ∫∫ |f x - f y| dγ dγ`. -/
private lemma jensen_step {f : E → ℝ} {C : ℝ≥0} (hf : LipschitzWith C f) :
    ∫ x, |f x - ∫ y, f y * gd y| * gd x ≤ ∫ p : E × E, |f p.1 - f p.2| * gd2 p := by
  have hfi : Integrable (fun y ↦ f y * gd y) :=
    integrable_mul_gd hf.continuous.aestronglyMeasurable (abs_le_of_lipschitz hf)
  have hF : Integrable (fun p : E × E ↦ |f p.1 - f p.2| * gd2 p) :=
    integrable_lip_diff hf continuous_fst continuous_snd
      (fun p ↦ le_add_of_nonneg_right (norm_nonneg _))
      (fun p ↦ le_add_of_nonneg_left (norm_nonneg _))
  have hm : ∀ x, f x - ∫ y, f y * gd y = ∫ y, (f x - f y) * gd y := by
    intro x
    have : (fun y ↦ (f x - f y) * gd y) = fun y ↦ f x * gd y - f y * gd y := by
      funext y; ring
    rw [this, integral_sub (integrable_gd.const_mul _) hfi, integral_const_mul, integral_gd,
      mul_one]
  have hpt : ∀ x, |f x - ∫ y, f y * gd y| * gd x ≤
      ∫ y, |f (x, y).1 - f (x, y).2| * gd2 (x, y) := by
    intro x
    have h1 : (fun y ↦ |f (x, y).1 - f (x, y).2| * gd2 (x, y)) =
        fun y ↦ gd x * |(f x - f y) * gd y| := by
      funext y; simp only [gd2, abs_mul, abs_of_pos (gd_pos y)]; ring
    rw [h1, integral_const_mul, hm x, mul_comm]
    exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (gd_pos x).le
  rw [Measure.volume_eq_prod E E, integral_prod _ hF]
  refine integral_mono ?_ hF.integral_prod_left hpt
  refine integrable_mul_gd ((hf.continuous.sub continuous_const).abs.aestronglyMeasurable)
    (a := |∫ y, f y * gd y| + |f 0|) (b := C)
    fun x ↦ ?_
  rw [abs_abs]
  have h1 := abs_le_of_lipschitz hf x
  have h2 := abs_sub_le (f x) 0 (∫ y, f y * gd y)
  simp only [sub_zero, zero_sub, abs_neg] at h2
  linarith

/-- The telescoping step of the rotation argument, with `N + 1` steps of length `h`. -/
private lemma telescope_step {f : E → ℝ} {C : ℝ≥0} (hf : LipschitzWith C f) (N : ℕ) :
    ∫ p : E × E, |f p.1 - f p.2| * gd2 p ≤
      (π / 2) * ∫ p : E × E, ((π / 2 / (N + 1))⁻¹ *
        |f (cos (π / 2 / (N + 1)) • p.1 + sin (π / 2 / (N + 1)) • p.2) - f p.1|) * gd2 p := by
  set h : ℝ := π / 2 / (N + 1) with hh
  have hfc := hf.continuous
  have hD : Integrable (fun p : E × E ↦ |f (cos h • p.1 + sin h • p.2) - f p.1| * gd2 p) :=
    integrable_lip_diff hf (by fun_prop) continuous_fst
      (fun p ↦ norm_smul_add_smul_le (abs_cos_le_one h) (abs_sin_le_one h) _ _)
      (fun p ↦ le_add_of_nonneg_right (norm_nonneg _))
  have hT : ∀ k : ℕ, Integrable (fun p : E × E ↦
      |f (rot ((k + 1) * h) p).1 - f (rot (k * h) p).1| * gd2 p) := fun k ↦
    integrable_lip_diff hf (continuous_fst.comp (continuous_rot _))
      (continuous_fst.comp (continuous_rot _)) (norm_rot_fst_le _) (norm_rot_fst_le _)
  have hterm : ∀ k : ℕ, ∫ p : E × E, |f (rot ((k + 1) * h) p).1 - f (rot (k * h) p).1| * gd2 p =
      ∫ p : E × E, |f (cos h • p.1 + sin h • p.2) - f p.1| * gd2 p := by
    intro k
    rw [← integral_comp_rot ((k : ℝ) * h)
      (fun p : E × E ↦ |f (cos h • p.1 + sin h • p.2) - f p.1| * gd2 p)]
    congr 1; funext p
    rw [gd2_rot, show ((k : ℝ) + 1) * h = k * h + h by ring, rot_add_fst]
  have hL : Integrable (fun p : E × E ↦ |f p.1 - f p.2| * gd2 p) :=
    integrable_lip_diff hf continuous_fst continuous_snd
      (fun p ↦ le_add_of_nonneg_right (norm_nonneg _))
      (fun p ↦ le_add_of_nonneg_left (norm_nonneg _))
  have hpt : ∀ p : E × E, |f p.1 - f p.2| * gd2 p ≤ ∑ k ∈ Finset.range (N + 1),
      |f (rot ((k + 1) * h) p).1 - f (rot (k * h) p).1| * gd2 p := by
    intro p
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (gd2_pos p).le
    have htel := Finset.sum_range_sub (fun k : ℕ ↦ f (rot (k * h) p).1) (N + 1)
    push_cast at htel
    have hN : ((N : ℝ) + 1) * h = π / 2 := by rw [hh]; field_simp
    have hrot0 : (rot (0 * h) p).1 = p.2 := by simp [rot]
    have hrotN : (rot (((N : ℝ) + 1) * h) p).1 = p.1 := by rw [hN]; simp [rot]
    rw [hrot0, hrotN] at htel
    rw [← htel]
    exact Finset.abs_sum_le_sum_abs _ _
  calc ∫ p : E × E, |f p.1 - f p.2| * gd2 p
      ≤ ∫ p : E × E, ∑ k ∈ Finset.range (N + 1),
          |f (rot ((k + 1) * h) p).1 - f (rot (k * h) p).1| * gd2 p :=
        integral_mono hL (integrable_finsetSum _ fun k _ ↦ hT k) hpt
    _ = ∑ k ∈ Finset.range (N + 1), ∫ p : E × E,
          |f (rot ((k + 1) * h) p).1 - f (rot (k * h) p).1| * gd2 p :=
        integral_finsetSum _ fun k _ ↦ hT k
    _ = (N + 1) * ∫ p : E × E, |f (cos h • p.1 + sin h • p.2) - f p.1| * gd2 p := by
        simp only [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    _ = (π / 2) * ∫ p : E × E, (h⁻¹ * |f (cos h • p.1 + sin h • p.2) - f p.1|) * gd2 p := by
        have : (fun p : E × E ↦ (h⁻¹ * |f (cos h • p.1 + sin h • p.2) - f p.1|) * gd2 p) =
            fun p ↦ h⁻¹ * (|f (cos h • p.1 + sin h • p.2) - f p.1| * gd2 p) := by
          funext p; ring
        rw [this, integral_const_mul, ← mul_assoc]
        congr 1
        rw [hh]; field_simp

/-- The rotation bound `∫∫ |f x - f y| ≤ (π/2) ∫∫ |Df(z) w|`. -/
private lemma rotation_bound {f : E → ℝ} {C : ℝ≥0} (hf : LipschitzWith C f) :
    ∫ p : E × E, |f p.1 - f p.2| * gd2 p ≤
      (π / 2) * ∫ p : E × E, |fderiv ℝ f p.1 p.2| * gd2 p := by
  have hfc := hf.continuous
  have hgc : Continuous (gd2 : E × E → ℝ) := continuous_gd2
  let h : ℕ → ℝ := fun N ↦ π / 2 / (N + 1)
  have hpos : ∀ N, 0 < h N := fun N ↦ by
    change 0 < π / 2 / ((N : ℝ) + 1); positivity
  have hle : ∀ N, h N ≤ 2 := fun N ↦
    (div_le_self (by positivity) (by simp)).trans (by linarith [pi_le_four])
  have hlim : Tendsto h atTop (𝓝[>] 0) := by
    have h1 : Tendsto h atTop (𝓝 0) := by
      have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (π / 2)
      rw [mul_zero] at this
      refine this.congr fun N ↦ ?_
      simp only [h]; ring
    exact tendsto_nhdsWithin_iff.2 ⟨h1, Eventually.of_forall hpos⟩
  have hae : ∀ᵐ p ∂(volume : Measure (E × E)), DifferentiableAt ℝ f p.1 :=
    Measure.quasiMeasurePreserving_fst.ae (hf.ae_differentiableAt (μ := volume))
  have hdct : Tendsto (fun N ↦ ∫ p : E × E,
      ((h N)⁻¹ * |f (cos (h N) • p.1 + sin (h N) • p.2) - f p.1|) * gd2 p) atTop
      (𝓝 (∫ p : E × E, |fderiv ℝ f p.1 p.2| * gd2 p)) := by
    refine tendsto_integral_of_dominated_convergence (fun p ↦ C * (‖p.1‖ + ‖p.2‖) * gd2 p)
      (fun N ↦ ?_) ?_ (fun N ↦ ae_of_all _ fun p ↦ ?_) ?_
    · exact Continuous.aestronglyMeasurable (by fun_prop)
    · refine integrable_mul_gd2 (by fun_prop) (a := 0) (b := C) fun p ↦ ?_
      rw [abs_of_nonneg (by positivity), zero_add]
    · rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.2 (hpos N).le)
        (abs_nonneg _)) (gd2_pos p).le)]
      exact mul_le_mul_of_nonneg_right (slope_bound hf (hpos N) (hle N) _ _) (gd2_pos p).le
    · filter_upwards [hae] with p hp
      exact ((tendsto_slope hp).comp hlim).mul_const _
  exact ge_of_tendsto' (hdct.const_mul (π / 2)) fun N ↦ telescope_step hf N

private lemma integral_mul_rexp_Ioi : ∫ t in Ioi (0 : ℝ), t * rexp (-π * t ^ 2) = (2 * π)⁻¹ := by
  have h := integral_mul_cexp_neg_mul_sq (b := (π : ℂ)) (by simpa using pi_pos)
  have h2 : (fun r : ℝ ↦ (r : ℂ) * Complex.exp (-(π : ℂ) * (r : ℂ) ^ 2)) =
      fun r : ℝ ↦ ((r * rexp (-π * r ^ 2) : ℝ) : ℂ) := by
    funext r
    simp only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_pow]
  rw [h2, integral_complex_ofReal] at h
  exact_mod_cast h

private lemma integral_abs_mul_gauss_real : ∫ t : ℝ, |t| * rexp (-π * t ^ 2) = 1 / π := by
  have h := integral_comp_abs (f := fun t : ℝ ↦ t * rexp (-π * t ^ 2))
  simp only [sq_abs] at h
  rw [h, integral_mul_rexp_Ioi]
  field_simp

private lemma integral_gauss_real : ∫ t : ℝ, rexp (-π * t ^ 2) = 1 := by
  rw [integral_gaussian, div_self pi_ne_zero, sqrt_one]

/-- `∫ |ℓ w| exp (-π ‖w‖²) dw = ‖ℓ‖ / π` for a linear form `ℓ`. -/
private lemma integral_abs_clm_mul_gd (ℓ : E →L[ℝ] ℝ) : ∫ w, |ℓ w| * gd w = ‖ℓ‖ / π := by
  rcases eq_or_ne ℓ 0 with rfl | hℓ
  · simp
  set u : E := (InnerProductSpace.toDual ℝ E).symm ℓ with hu
  have hu0 : u ≠ 0 := by
    intro h0; apply hℓ
    rw [← (InnerProductSpace.toDual ℝ E).apply_symm_apply ℓ, ← hu, h0, map_zero]
  have hnu : ‖u‖ = ‖ℓ‖ := by rw [hu, LinearIsometryEquiv.norm_map]
  have hℓu : ∀ w, ℓ w = ⟪u, w⟫ := fun w ↦ InnerProductSpace.toDual_symm_apply.symm
  have hupos : 0 < ‖u‖ := norm_pos_iff.2 hu0
  set e : E := ‖u‖⁻¹ • u with he
  have hne : ‖e‖ = 1 := by
    rw [he, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hupos.le), inv_mul_cancel₀ hupos.ne']
  have : Nontrivial E := ⟨⟨u, 0, hu0⟩⟩
  have hn : 0 < Module.finrank ℝ E := Module.finrank_pos
  let i₀ : Fin (Module.finrank ℝ E) := ⟨0, hn⟩
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (𝕜 := ℝ) (E := E) (ι := Fin (Module.finrank ℝ E)) (by simp) (v := fun _ ↦ e) (s := {i₀})
    ⟨fun _ ↦ hne, fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩
  have hbi : b i₀ = e := hb i₀ (Set.mem_singleton _)
  have hpt : ∀ w, |ℓ w| * gd w = ‖u‖ * (|b.repr w i₀| * rexp (-π * ‖b.repr w‖ ^ 2)) := by
    intro w
    have h1 : ℓ w = ‖u‖ * b.repr w i₀ := by
      rw [hℓu, b.repr_apply_apply, hbi, he, real_inner_smul_left, ← mul_assoc,
        mul_inv_cancel₀ hupos.ne', one_mul]
    unfold gd
    rw [h1, abs_mul, abs_of_pos hupos, b.repr.norm_map w, mul_assoc]
  simp_rw [hpt]
  rw [integral_const_mul]
  have hmp := b.measurePreserving_repr.integral_comp b.repr.toHomeomorph.measurableEmbedding
    (fun x : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ↦ |x i₀| * rexp (-π * ‖x‖ ^ 2))
  rw [hmp]
  have hmp2 := (PiLp.volume_preserving_toLp (Fin (Module.finrank ℝ E))).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding
    (fun x : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ↦ |x i₀| * rexp (-π * ‖x‖ ^ 2))
  rw [← hmp2]
  have hprod : ∀ y : Fin (Module.finrank ℝ E) → ℝ,
      |(WithLp.toLp 2 y) i₀| * rexp (-π * ‖WithLp.toLp 2 y‖ ^ 2) =
        ∏ i, (if i = i₀ then |y i| else 1) * rexp (-π * y i ^ 2) := by
    intro y
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    rw [← Real.exp_sum, ← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
  have hfp := integral_fintype_prod_volume_eq_prod (E := fun _ : Fin (Module.finrank ℝ E) ↦ ℝ)
    (fun i (t : ℝ) ↦ (if i = i₀ then |t| else 1) * rexp (-π * t ^ 2))
  have hint : ∀ i, ∫ t : ℝ, (if i = i₀ then |t| else 1) * rexp (-π * t ^ 2) =
      if i = i₀ then 1 / π else 1 := by
    intro i
    by_cases hi : i = i₀
    · simp only [hi, ↓reduceIte]; exact integral_abs_mul_gauss_real
    · simp only [hi, ↓reduceIte, one_mul]; exact integral_gauss_real
  have hI : ∫ y : Fin (Module.finrank ℝ E) → ℝ,
      |(WithLp.toLp 2 y) i₀| * rexp (-π * ‖WithLp.toLp 2 y‖ ^ 2) = 1 / π := by
    rw [integral_congr_ae (ae_of_all _ hprod), hfp]
    simp_rw [hint]
    rw [Finset.prod_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
  refine (congrArg (‖u‖ * ·) hI).trans ?_
  rw [hnu]
  ring

/-- **Gaussian $L^1$ Poincaré inequality.** Let $E$ be a finite-dimensional real inner product space
with its standard Lebesgue measure (the unit cube of every orthonormal basis has volume $1$), and
let $d\gamma(x) = e^{-\pi \lVert x \rVert^2} \, dx$, a probability measure on $E$. For every
Lipschitz function $f : E \to \mathbb{R}$, $\int_E \bigl| f(x) - \int_E f \, d\gamma \bigr| \,
d\gamma(x) \le \frac{1}{2} \int_E \lVert Df(x) \rVert \, d\gamma(x)$, where $Df(x)$ is the Fréchet
derivative of $f$ at $x$ and $\lVert Df(x) \rVert$ its operator norm, taken to be $0$ at the points
where $f$ is not differentiable (a null set, by Rademacher's theorem). The constant $1/2$ does not
depend on the dimension. -/
theorem integral_abs_sub_integral_le {f : E → ℝ} {C : ℝ≥0} (hf : LipschitzWith C f) :
    ∫ x, |f x - ∫ y, f y * rexp (-π * ‖y‖ ^ 2)| * rexp (-π * ‖x‖ ^ 2) ≤
      (1 / 2) * ∫ x, ‖fderiv ℝ f x‖ * rexp (-π * ‖x‖ ^ 2) := by
  change ∫ x, |f x - ∫ y, f y * gd y| * gd x ≤ (1 / 2) * ∫ x, ‖fderiv ℝ f x‖ * gd x
  refine (jensen_step hf).trans ((rotation_bound hf).trans (le_of_eq ?_))
  have hmeas : Measurable (fun p : E × E ↦ fderiv ℝ f p.1 p.2) :=
    isBoundedBilinearMap_apply.continuous.measurable.comp
      (((measurable_fderiv ℝ f).comp measurable_fst).prodMk measurable_snd)
  have hI : Integrable (fun p : E × E ↦ |fderiv ℝ f p.1 p.2| * gd2 p) := by
    refine integrable_mul_gd2 (continuous_abs.measurable.comp hmeas).aestronglyMeasurable
      (a := 0) (b := C) fun p ↦ ?_
    rw [abs_abs, zero_add]
    calc |fderiv ℝ f p.1 p.2| ≤ ‖fderiv ℝ f p.1‖ * ‖p.2‖ := by
          rw [← Real.norm_eq_abs]; exact (fderiv ℝ f p.1).le_opNorm p.2
      _ ≤ C * ‖p.2‖ :=
          mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hf) (norm_nonneg _)
      _ ≤ C * (‖p.1‖ + ‖p.2‖) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) C.2
  rw [Measure.volume_eq_prod E E, integral_prod _ hI]
  have hin : ∀ z, ∫ w, |fderiv ℝ f (z, w).1 (z, w).2| * gd2 (z, w) =
      gd z * (‖fderiv ℝ f z‖ / π) := by
    intro z
    have : (fun w ↦ |fderiv ℝ f (z, w).1 (z, w).2| * gd2 (z, w)) =
        fun w ↦ gd z * (|fderiv ℝ f z w| * gd w) := by
      funext w; simp only [gd2]; ring
    rw [this, integral_const_mul, integral_abs_clm_mul_gd]
  simp_rw [hin]
  rw [← integral_const_mul, ← integral_const_mul]
  congr 1
  funext z
  field_simp
end Inner
end MathlibExt.GaussianMeasure
