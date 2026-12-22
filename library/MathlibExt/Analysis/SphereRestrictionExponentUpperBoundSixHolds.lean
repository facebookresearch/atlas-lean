/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import MathlibExt.Analysis.SphereRestrictionExponentLowerBoundThreeHolds
public import MathlibExt.Analysis.SphereRestrictionExponentUpperBoundInfinityHolds

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Constructions.HaarToSphere

@[expose] public section

/-!
# An upper bound for the sphere restriction exponent

`upperBoundSix_holds` follows from the fourth moment estimate. Gaussian weights
allow the Fourier transform of the constant density to control this moment.
-/

/-
Portions of the sphere-kernel and differentiation helpers are adapted from
`openai/math`, revision `231fff3d84657fd4e36282e32c099d048bbe6b68`:
`lean/OAI/Analysis/Fourier/Radial/TrigIntegral.lean`,
`lean/OAI/Analysis/Fourier/Radial/Curve.lean`, and
`lean/OAI/Analysis/Fourier/Radial/Sphere/Kernel.lean`,
`lean/OAI/Analysis/Fourier/Radial/Sphere/Derivatives.lean`,
`lean/OAI/Analysis/Fourier/Radial/Sphere/Transverse.lean`,
`lean/OAI/Analysis/Fourier/Radial/Sphere/ODE.lean`, and
`lean/OAI/Analysis/Fourier/Radial/Sphere/Fourier.lean`.
The repository licenses these files under the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0).
The source files do not name individual authors or copyright holders.
-/

noncomputable section

open scoped ENNReal
open MeasureTheory

namespace MathlibExt.Analysis.SphereRestrictionExponentWanted

/-- Stein's 1967 row: `C₄₆ ≤ 6`. -/
def upperBoundSix : Prop := restrictionExponent ≤ (6 : ENNReal)

section Helpers

open Set Filter Metric
open scoped Topology Pointwise FourierTransform ComplexConjugate

private instance finiteSurface : IsFiniteMeasure surfaceMeasure := by
  obtain ⟨_, _, h⟩ := upperBoundInfinity_holds
  have hi : Integrable (fun _ : AmbientSpace ↦ (1 : ℂ)) surfaceMeasure := by
    simpa using (h _ (memLp_top_const 1)).1 0
  simpa using integrable_const_iff.mp hi

private theorem hasDerivAt_trigIntegral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {w a b : X → ℝ} (hw : Integrable w μ) (ha : Measurable a) (hb : Measurable b)
    {K : ℝ} (hK : ∀ᵐ y ∂μ, |b y| ≤ K)
    {φ ψ : ℝ → ℝ} (hφ : ∀ t, HasDerivAt φ (ψ t) t) (hψ : Measurable ψ)
    (hφbound : ∀ t, |φ t| ≤ 1) (hψbound : ∀ t, |ψ t| ≤ 1) (x : ℝ) :
    HasDerivAt (fun t => ∫ y, w y * φ (a y + t * b y) ∂μ)
      (∫ y, w y * b y * ψ (a y + x * b y) ∂μ) x := by
  have hφm : Measurable φ := (show Continuous φ from
    (show Differentiable ℝ φ from fun t => (hφ t).differentiableAt).continuous).measurable
  have hm (t : ℝ) : Measurable (fun y => a y + t * b y) := ha.add (hb.const_mul t)
  have hi (t : ℝ) : Integrable (fun y => w y * φ (a y + t * b y)) μ := by
    apply hw.norm.mono' (hw.aestronglyMeasurable.mul ((hφm.comp (hm t)).aestronglyMeasurable))
    filter_upwards [] with y
    change |w y * φ (a y + t * b y)| ≤ |w y|
    rw [abs_mul]
    nlinarith [abs_nonneg (w y), hφbound (a y + t * b y)]
  have hd (t : ℝ) (y : X) : HasDerivAt (fun s => w y * φ (a y + s * b y))
      (w y * b y * ψ (a y + t * b y)) t := by
    have H := ((hφ (a y + t * b y)).comp t
      (((hasDerivAt_id t).mul_const (b y)).const_add (a y))).const_mul (w y)
    change HasDerivAt (fun s => w y * φ (a y + s * b y))
      (w y * (ψ (a y + t * b y) * (1 * b y))) t at H
    convert H using 1 ; ring
  have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := fun t y => w y * φ (a y + t * b y))
    (F' := fun t y => w y * b y * ψ (a y + t * b y))
    (s := Set.univ) (Filter.univ_mem : Set.univ ∈ 𝓝 x)
    (Eventually.of_forall fun t => (hi t).aestronglyMeasurable) (hi x)
    ((hw.aestronglyMeasurable.mul hb.aestronglyMeasurable).mul
      (hψ.comp (hm x)).aestronglyMeasurable)
    (bound := fun y => |w y| * K) ?_ (hw.abs.mul_const K)
    (Eventually.of_forall fun y t _ => hd t y)
  · exact H.2
  · filter_upwards [hK] with y hy
    intro t ht
    simp only [Real.norm_eq_abs, abs_mul]
    have hK0 : 0 ≤ K := (abs_nonneg _).trans hy
    calc
      |w y| * |b y| * |ψ (a y + t * b y)| ≤ |w y| * K * 1 := by
        gcongr
        exact hψbound _
      _ = _ := mul_one _

private theorem hasDerivAt_cosineIntegral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {w a b : X → ℝ} (hw : Integrable w μ) (ha : Measurable a) (hb : Measurable b)
    {K : ℝ} (hK : ∀ᵐ y ∂μ, |b y| ≤ K) (x : ℝ) :
    HasDerivAt (fun t => ∫ y, w y * Real.cos (a y + t * b y) ∂μ)
      (∫ y, -(w y * b y * Real.sin (a y + x * b y)) ∂μ) x := by
  convert hasDerivAt_trigIntegral hw ha hb hK Real.hasDerivAt_cos
    Real.measurable_sin.neg Real.abs_cos_le_one
    (fun t => by simpa only [abs_neg] using Real.abs_sin_le_one t) x using 1
  congr 1
  funext y
  ring

private theorem hasDerivAt_sineIntegral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {w a b : X → ℝ} (hw : Integrable w μ) (ha : Measurable a) (hb : Measurable b)
    {K : ℝ} (hK : ∀ᵐ y ∂μ, |b y| ≤ K) (x : ℝ) :
    HasDerivAt (fun t => ∫ y, w y * Real.sin (a y + t * b y) ∂μ)
      (∫ y, w y * b y * Real.cos (a y + x * b y) ∂μ) x :=
  hasDerivAt_trigIntegral hw ha hb hK Real.hasDerivAt_sin
    Real.measurable_cos Real.abs_sin_le_one Real.abs_cos_le_one x

private def radialTransverseCurve (r t : ℝ) : ℝ := Real.sqrt (r ^ 2 + t ^ 2)

private theorem radialTransverseCurve_pos {r : ℝ} (hr : 0 < r) (t : ℝ) :
    0 < radialTransverseCurve r t := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg t])

private theorem radialTransverseCurve_zero {r : ℝ} (hr : 0 < r) :
    radialTransverseCurve r 0 = r := by
  simp only [radialTransverseCurve, sq, zero_mul, add_zero, Real.sqrt_mul_self hr.le]

private theorem hasDerivAt_radialTransverseCurve {r : ℝ} (hr : 0 < r) (t : ℝ) :
    HasDerivAt (radialTransverseCurve r) (t / radialTransverseCurve r t) t := by
  have H := (((hasDerivAt_id t).pow 2).const_add (r ^ 2)).sqrt
    (by nlinarith [sq_nonneg t] : r ^ 2 + t ^ 2 ≠ 0)
  unfold radialTransverseCurve
  convert H using 1
  · rfl
  · change t / Real.sqrt (r ^ 2 + t ^ 2) =
      (2 : ℝ) * t ^ (2 - 1 : ℕ) * 1 / (2 * Real.sqrt (r ^ 2 + t ^ 2))
    norm_num
    ring

private theorem hasDerivAt_radialTransverseSlope {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t => t / radialTransverseCurve r t) (1 / r) 0 := by
  have H := (hasDerivAt_id (0 : ℝ)).div (hasDerivAt_radialTransverseCurve hr 0)
    (radialTransverseCurve_pos hr 0).ne'
  change HasDerivAt (fun t => t / radialTransverseCurve r t)
    ((1 * radialTransverseCurve r 0 - 0 * (0 / radialTransverseCurve r 0)) /
      radialTransverseCurve r 0 ^ 2) 0 at H
  convert H using 1
  rw [radialTransverseCurve_zero hr]
  field_simp
  ; ring

private theorem hasDerivAt_radialTransverseSecond {r h : ℝ} {g : ℝ → ℝ}
    (hr : 0 < r) (hg : HasDerivAt g h r) :
    HasDerivAt (fun t => g (radialTransverseCurve r t) * (t / radialTransverseCurve r t))
      (g r / r) 0 := by
  have hq : HasDerivAt (radialTransverseCurve r) 0 0 := by
    simpa only [zero_div] using hasDerivAt_radialTransverseCurve hr 0
  have hgq : HasDerivAt (fun t => g (radialTransverseCurve r t)) 0 0 := by
    have hg' : HasDerivAt g h (radialTransverseCurve r 0) := by
      simpa only [radialTransverseCurve_zero hr] using hg
    have H := hg'.comp 0 hq
    simpa only [radialTransverseCurve_zero hr, mul_zero, Function.comp_def] using H
  have H := hgq.mul (hasDerivAt_radialTransverseSlope hr)
  change HasDerivAt (fun t => g (radialTransverseCurve r t) * (t / radialTransverseCurve r t))
    (0 * (0 / radialTransverseCurve r 0) + g (radialTransverseCurve r 0) * (1 / r)) 0 at H
  simpa only [zero_mul, add_zero, zero_div, radialTransverseCurve_zero hr,
    zero_add, mul_one_div] using H

private theorem measurePreserving_sphere_orthogonal (e : AmbientSpace ≃ₗᵢ[ℝ] AmbientSpace) :
    MeasurePreserving e surfaceMeasure surfaceMeasure := by
  have h : MeasurePreserving e (Measure.euclideanHausdorffMeasure 2)
      (Measure.euclideanHausdorffMeasure 2) :=
    e.toIsometryEquiv.measurePreserving_euclideanHausdorffMeasure 2
  have heq : e ⁻¹' unitSphere = unitSphere := by
    ext x
    simp only [unitSphere, Set.mem_preimage, Metric.mem_sphere, dist_zero_right, e.norm_map]
  have hp := h.restrict_preimage (Metric.isClosed_sphere.measurableSet : MeasurableSet unitSphere)
  change MeasurePreserving e ((Measure.euclideanHausdorffMeasure 2).restrict (e ⁻¹' unitSphere))
    ((Measure.euclideanHausdorffMeasure 2).restrict unitSphere) at hp
  rw [heq] at hp
  exact hp

private theorem ae_sphere_norm : ∀ᵐ ω ∂surfaceMeasure, ‖ω‖ = 1 := by
  filter_upwards [ae_restrict_mem (μ := Measure.euclideanHausdorffMeasure 2)
    (Metric.isClosed_sphere.measurableSet : MeasurableSet unitSphere)] with ω hω
  simpa [unitSphere] using hω

private def sphereCosineKernel (μ : Measure AmbientSpace) (x : AmbientSpace) : ℝ :=
  ∫ ω, Real.cos (inner ℝ x ω) ∂μ

private def axisSphereCosineKernel (μ : Measure AmbientSpace) (v : AmbientSpace) (r : ℝ) : ℝ :=
  sphereCosineKernel μ (r • v)

private theorem sphereCosineKernel_orthogonal {μ : Measure AmbientSpace}
    (hinv : ∀ e : AmbientSpace ≃ₗᵢ[ℝ] AmbientSpace, MeasurePreserving e μ μ)
    (e : AmbientSpace ≃ₗᵢ[ℝ] AmbientSpace) (x : AmbientSpace) :
    sphereCosineKernel μ (e x) = sphereCosineKernel μ x := by
  have H := (hinv e).integral_comp
    e.toHomeomorph.measurableEmbedding (fun ω => Real.cos (inner ℝ (e x) ω))
  simpa only [sphereCosineKernel, e.inner_map_map] using H.symm

private theorem sphereCosineKernel_eq_of_norm_eq {μ : Measure AmbientSpace}
    (hinv : ∀ e : AmbientSpace ≃ₗᵢ[ℝ] AmbientSpace, MeasurePreserving e μ μ) {x y : AmbientSpace}
    (h : ‖x‖ = ‖y‖) : sphereCosineKernel μ x = sphereCosineKernel μ y := by
  let e : AmbientSpace ≃ₗᵢ[ℝ] AmbientSpace := (ℝ ∙ (x - y))ᗮ.reflection
  have he : e x = y := Submodule.reflection_sub h
  rw [← he]
  exact (sphereCosineKernel_orthogonal hinv e x).symm

private theorem sphereCosineKernel_radial {μ : Measure AmbientSpace}
    (hinv : ∀ e : AmbientSpace ≃ₗᵢ[ℝ] AmbientSpace, MeasurePreserving e μ μ) {v : AmbientSpace}
    (hv : ‖v‖ = 1)
    (x : AmbientSpace) : sphereCosineKernel μ x = axisSphereCosineKernel μ v ‖x‖ := by
  apply sphereCosineKernel_eq_of_norm_eq hinv
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x), hv, mul_one]

private theorem axisSphereCosineKernel_zero {μ : Measure AmbientSpace} (v : AmbientSpace) :
    axisSphereCosineKernel μ v 0 = (μ).real univ := by
  simp [axisSphereCosineKernel, sphereCosineKernel]

private theorem ae_sphere_inner_bound {μ : Measure AmbientSpace} (hsupp : ∀ᵐ ω ∂μ, ‖ω‖ = 1)
    (v : AmbientSpace) :
    ∀ᵐ ω ∂μ, |inner ℝ v ω| ≤ ‖v‖ := by
  filter_upwards [hsupp] with ω hω
  simpa only [hω, mul_one] using abs_real_inner_le_norm v ω

private theorem integrable_sphere_inner {μ : Measure AmbientSpace} [IsFiniteMeasure μ]
    (hsupp : ∀ᵐ ω ∂μ, ‖ω‖ = 1) (v : AmbientSpace) :
    Integrable (fun ω => inner ℝ v ω) (μ) := by
  apply (integrable_const (μ := μ) ‖v‖).mono' (by fun_prop)
  exact ae_sphere_inner_bound hsupp v

private def sphereCosineLineDeriv (μ : Measure AmbientSpace) (x v : AmbientSpace) (t : ℝ) : ℝ :=
  ∫ ω, -(inner ℝ v ω) * Real.sin (inner ℝ (x + t • v) ω) ∂μ

private def sphereCosineLineSecond (μ : Measure AmbientSpace) (x v : AmbientSpace) (t : ℝ) : ℝ :=
  ∫ ω, -(inner ℝ v ω) ^ 2 * Real.cos (inner ℝ (x + t • v) ω) ∂μ

private theorem hasDerivAt_sphereCosineLine {μ : Measure AmbientSpace} [IsFiniteMeasure μ]
    (hsupp : ∀ᵐ ω ∂μ, ‖ω‖ = 1) (x v : AmbientSpace) (t : ℝ) :
    HasDerivAt (fun s => sphereCosineKernel μ (x + s • v)) (sphereCosineLineDeriv μ x v t) t := by
  have H := hasDerivAt_cosineIntegral
    (w := fun _ : AmbientSpace => (1 : ℝ))
    (a := fun ω => inner ℝ x ω) (b := fun ω => inner ℝ v ω)
    (integrable_const _) (by fun_prop) (by fun_prop) (ae_sphere_inner_bound hsupp v) t
  simpa only [sphereCosineKernel, sphereCosineLineDeriv, one_mul, neg_mul,
    inner_add_left, real_inner_smul_left] using H

private theorem hasDerivAt_sphereCosineLineDeriv {μ : Measure AmbientSpace} [IsFiniteMeasure μ]
    (hsupp : ∀ᵐ ω ∂μ, ‖ω‖ = 1) (x v : AmbientSpace) (t : ℝ) :
    HasDerivAt (sphereCosineLineDeriv μ x v) (sphereCosineLineSecond μ x v t) t := by
  have H := hasDerivAt_sineIntegral (integrable_sphere_inner hsupp v).neg
    (a := fun ω => inner ℝ x ω) (b := fun ω => inner ℝ v ω)
    (by fun_prop) (by fun_prop) (ae_sphere_inner_bound hsupp v) t
  convert H using 1
  · funext s
    simp only [sphereCosineLineDeriv, inner_add_left, real_inner_smul_left, Pi.neg_apply]
  · apply integral_congr_ae
    filter_upwards [] with ω
    simp only [inner_add_left, real_inner_smul_left, Pi.neg_apply]
    ring

private theorem hasDerivAt_axisSphereCosineKernel {μ : Measure AmbientSpace} [IsFiniteMeasure μ]
    (hsupp : ∀ᵐ ω ∂μ, ‖ω‖ = 1) (v : AmbientSpace) (t : ℝ) :
    HasDerivAt (axisSphereCosineKernel μ v) (sphereCosineLineDeriv μ 0 v t) t := by
  change HasDerivAt (fun s => sphereCosineKernel μ (s • v)) _ t
  simpa only [zero_add] using hasDerivAt_sphereCosineLine hsupp 0 v t

private theorem norm_orthogonal_line {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v w : E} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hvw : inner ℝ v w = 0) (r t : ℝ) :
    ‖r • v + t • w‖ = radialTransverseCurve r t := by
  have H : ‖r • v + t • w‖ ^ 2 = r ^ 2 + t ^ 2 := by
    rw [norm_add_sq_real]
    simp only [norm_smul, Real.norm_eq_abs, hv, hw, mul_one,
      real_inner_smul_left, real_inner_smul_right, hvw, mul_zero, add_zero,
      sq_abs]
  calc
    _ = Real.sqrt (‖r • v + t • w‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ = radialTransverseCurve r t := congrArg Real.sqrt H

private theorem sphereCosine_transverse_deriv {μ : Measure AmbientSpace} [IsFiniteMeasure μ]
    (hsupp : ∀ᵐ ω ∂μ, ‖ω‖ = 1)
    (hinv : ∀ e : AmbientSpace ≃ₗᵢ[ℝ] AmbientSpace, MeasurePreserving e μ μ) {v w : AmbientSpace}
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : inner ℝ v w = 0)
    {r : ℝ} (hr : 0 < r) (t : ℝ) :
    sphereCosineLineDeriv μ (r • v) w t =
      sphereCosineLineDeriv μ 0 v (radialTransverseCurve r t) *
        (t / radialTransverseCurve r t) := by
  have H := (hasDerivAt_axisSphereCosineKernel hsupp v (radialTransverseCurve r t)).comp t
    (hasDerivAt_radialTransverseCurve hr t)
  have Heq : (fun s => sphereCosineKernel μ (r • v + s • w)) =
      (fun s => axisSphereCosineKernel μ v (radialTransverseCurve r s)) := by
    funext s
    rw [sphereCosineKernel_radial hinv hv, norm_orthogonal_line hv hw hvw]
  apply (hasDerivAt_sphereCosineLine hsupp (r • v) w t).unique
  rw [Heq]
  exact H

private theorem sphereCosine_transverse_second {μ : Measure AmbientSpace} [IsFiniteMeasure μ]
    (hsupp : ∀ᵐ ω ∂μ, ‖ω‖ = 1)
    (hinv : ∀ e : AmbientSpace ≃ₗᵢ[ℝ] AmbientSpace, MeasurePreserving e μ μ) {v w : AmbientSpace}
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : inner ℝ v w = 0)
    {r : ℝ} (hr : 0 < r) :
    sphereCosineLineSecond μ (r • v) w 0 = sphereCosineLineDeriv μ 0 v r / r := by
  have H := hasDerivAt_radialTransverseSecond hr
    (hasDerivAt_sphereCosineLineDeriv hsupp 0 v r)
  apply (hasDerivAt_sphereCosineLineDeriv hsupp (r • v) w 0).unique
  have Heq : sphereCosineLineDeriv μ (r • v) w =
      (fun t => sphereCosineLineDeriv μ 0 v (radialTransverseCurve r t) *
        (t / radialTransverseCurve r t)) := by
    funext t
    exact sphereCosine_transverse_deriv hsupp hinv hv hw hvw hr t
  rw [Heq]
  exact H

private theorem integrable_sphereCosine_second {μ : Measure AmbientSpace} [IsFiniteMeasure μ]
    (hsupp : ∀ᵐ ω ∂μ, ‖ω‖ = 1) (x v : AmbientSpace) :
    Integrable (fun ω => -(inner ℝ v ω) ^ 2 * Real.cos (inner ℝ x ω))
      (μ) := by
  apply (integrable_const (μ := μ) (‖v‖ ^ 2)).mono'
    (by fun_prop)
  filter_upwards [ae_sphere_inner_bound hsupp v] with ω hω
  simp only [Real.norm_eq_abs, abs_mul, abs_neg, abs_pow]
  calc
    _ ≤ ‖v‖ ^ 2 * 1 := mul_le_mul (by gcongr) (Real.abs_cos_le_one _)
      (abs_nonneg _) (sq_nonneg _)
    _ = _ := mul_one _

private theorem sum_sphereCosineLineSecond {μ : Measure AmbientSpace} [IsFiniteMeasure μ]
    (hsupp : ∀ᵐ ω ∂μ, ‖ω‖ = 1)
    (b : OrthonormalBasis (Fin 3) ℝ (AmbientSpace)) (x : AmbientSpace) :
    ∑ j, sphereCosineLineSecond μ x (b j) 0 = -sphereCosineKernel μ x := by
  simp only [sphereCosineLineSecond, zero_smul, add_zero]
  rw [← MeasureTheory.integral_finsetSum _
    (fun j _ => integrable_sphereCosine_second hsupp x (b j))]
  calc
    _ = ∫ ω, -Real.cos (inner ℝ x ω) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hsupp] with ω hω
      rw [← Finset.sum_mul, Finset.sum_neg_distrib, b.sum_sq_inner_right, hω]
      ring
    _ = -sphereCosineKernel μ x := integral_neg _

private theorem sphereCosineLineSecond_axis {μ : Measure AmbientSpace} (v : AmbientSpace) (r : ℝ) :
    sphereCosineLineSecond μ (r • v) v 0 = sphereCosineLineSecond μ 0 v r := by
  simp only [sphereCosineLineSecond, zero_smul, add_zero, zero_add]

private theorem sphereCosine_bessel_equation {μ : Measure AmbientSpace} [IsFiniteMeasure μ]
    (hsupp : ∀ᵐ ω ∂μ, ‖ω‖ = 1)
    (hinv : ∀ e : AmbientSpace ≃ₗᵢ[ℝ] AmbientSpace, MeasurePreserving e μ μ)
    (b : OrthonormalBasis (Fin 3) ℝ (AmbientSpace)) (i : Fin 3)
    {r : ℝ} (hr : 0 < r) :
    sphereCosineLineSecond μ 0 (b i) r =
      -((3 : ℝ) - 1) / r * sphereCosineLineDeriv μ 0 (b i) r -
        axisSphereCosineKernel μ (b i) r := by
  have H := sum_sphereCosineLineSecond hsupp b (r • b i)
  have heq (j : Fin 3) : sphereCosineLineSecond μ (r • b i) (b j) 0 =
      sphereCosineLineDeriv μ 0 (b i) r / r +
        if j = i then sphereCosineLineSecond μ 0 (b i) r -
          sphereCosineLineDeriv μ 0 (b i) r / r else 0 := by
    by_cases hji : j = i
    · subst j
      rw [sphereCosineLineSecond_axis, ite_eq_left rfl]
      ring
    · rw [ite_eq_right hji, add_zero]
      exact sphereCosine_transverse_second hsupp hinv (b.norm_eq_one i) (b.norm_eq_one j)
        (b.inner_eq_zero (Ne.symm hji)) hr
  simp_rw [heq] at H
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at H
  change _ = -axisSphereCosineKernel μ (b i) r at H
  linear_combination H

private theorem axisSphereCosineKernel_formula {μ : Measure AmbientSpace} [IsFiniteMeasure μ]
    (hsupp : ∀ᵐ ω ∂μ, ‖ω‖ = 1)
    (hinv : ∀ e : AmbientSpace ≃ₗᵢ[ℝ] AmbientSpace, MeasurePreserving e μ μ)
    (r : ℝ) (hr : 0 < r) :
    r * axisSphereCosineKernel μ (EuclideanSpace.basisFun (Fin 3) ℝ 0) r =
      μ.real univ * Real.sin r := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let K := axisSphereCosineKernel μ (b 0)
  let D := sphereCosineLineDeriv μ 0 (b 0)
  let S := sphereCosineLineSecond μ 0 (b 0)
  have hK (t : ℝ) : HasDerivAt K (D t) t := hasDerivAt_axisSphereCosineKernel hsupp (b 0) t
  have hD (t : ℝ) : HasDerivAt D (S t) t := hasDerivAt_sphereCosineLineDeriv hsupp 0 (b 0) t
  have hS (t : ℝ) (ht : 0 < t) : S t = -2 / t * D t - K t := by
    convert sphereCosine_bessel_equation hsupp hinv b 0 ht using 1
    norm_num [S, D, K]
  let u : ℝ → ℝ := fun t ↦ t * K t
  let v : ℝ → ℝ := fun t ↦ K t + t * D t
  have hu (t : ℝ) : HasDerivAt u (v t) t := by
    convert! (hasDerivAt_id t).mul (hK t) using 1
    simp [v, id]
  have hv (t : ℝ) (ht : 0 < t) : HasDerivAt v (-u t) t := by
    have H := (hK t).add ((hasDerivAt_id t).mul (hD t))
    convert! H using 1
    simp only [u, one_mul, id]
    rw [hS t ht]
    field_simp
    ring
  let A : ℝ → ℝ := fun t ↦ u t * Real.sin t + v t * Real.cos t
  let B : ℝ → ℝ := fun t ↦ u t * Real.cos t - v t * Real.sin t
  have hA (t : ℝ) (ht : 0 < t) : HasDerivAt A 0 t := by
    have H := ((hu t).mul (Real.hasDerivAt_sin t)).add ((hv t ht).mul (Real.hasDerivAt_cos t))
    convert! H using 1
    ring
  have hB (t : ℝ) (ht : 0 < t) : HasDerivAt B 0 t := by
    have H := ((hu t).mul (Real.hasDerivAt_cos t)).sub ((hv t ht).mul (Real.hasDerivAt_sin t))
    convert! H using 1
    ring
  have hKdiff : Differentiable ℝ K := fun t ↦ (hK t).differentiableAt
  have hKc := hKdiff.continuous
  have hDdiff : Differentiable ℝ D := fun t ↦ (hD t).differentiableAt
  have hDc := hDdiff.continuous
  have hAc : Continuous A := by dsimp [A, u, v]; fun_prop
  have hBc : Continuous B := by dsimp [B, u, v]; fun_prop
  have hconst (f : ℝ → ℝ) (hfc : Continuous f)
      (hfd : ∀ t, 0 < t → HasDerivAt f 0 t) : ∀ t, 0 < t → f t = f 0 := by
    have heq (t : ℝ) (ht : 0 < t) : f t = f 1 :=
      isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
        (fun z hz ↦ (hfd z hz).differentiableAt.differentiableWithinAt)
        (fun z hz ↦ (hfd z hz).deriv) ht zero_lt_one
    have hclosed : IsClosed {t : ℝ | f t = f 1} := isClosed_eq hfc continuous_const
    have hsub : Ioi (0 : ℝ) ⊆ {t | f t = f 1} := fun t ht ↦ heq t ht
    have hzero : f 0 = f 1 :=
      (hclosed.closure_subset_iff.mpr hsub) (by simp : (0 : ℝ) ∈ closure (Ioi 0))
    intro t ht
    exact (heq t ht).trans hzero.symm
  have hAeq : A r = μ.real univ := by
    rw [hconst A hAc hA r hr]
    simp [A, u, v, K, axisSphereCosineKernel_zero]
  have hBeq : B r = 0 := by
    rw [hconst B hBc hB r hr]
    simp [B, u, v]
  change u r = μ.real univ * Real.sin r
  calc
    u r = A r * Real.sin r + B r * Real.cos r := by
      dsimp [A, B]
      linear_combination -(u r) * Real.sin_sq_add_cos_sq r
    _ = _ := by rw [hAeq, hBeq]; ring

private theorem integral_sphere_sine_eq_zero {μ : Measure AmbientSpace}
    (hinv : ∀ e : AmbientSpace ≃ₗᵢ[ℝ] AmbientSpace, MeasurePreserving e μ μ)
    (x : AmbientSpace) : (∫ ω, Real.sin (inner ℝ x ω) ∂μ) = 0 := by
  let e : AmbientSpace ≃ₗᵢ[ℝ] AmbientSpace := LinearIsometryEquiv.neg ℝ
  have H := (hinv e).integral_comp e.toHomeomorph.measurableEmbedding
    (fun ω ↦ Real.sin (inner ℝ x ω))
  have He (ω : AmbientSpace) : e ω = -ω := rfl
  simp only [He, inner_neg_right, Real.sin_neg, integral_neg] at H
  linarith

private theorem fourierIntegral_one_eq_cosine {μ : Measure AmbientSpace} [IsFiniteMeasure μ]
    (hinv : ∀ e : AmbientSpace ≃ₗᵢ[ℝ] AmbientSpace, MeasurePreserving e μ μ)
    (x : AmbientSpace) :
    VectorFourier.fourierIntegral Real.fourierChar μ (innerₗ AmbientSpace)
      (fun _ ↦ (1 : ℂ)) x = (sphereCosineKernel μ ((-2 * Real.pi) • x) : ℂ) := by
  let z : AmbientSpace := (-2 * Real.pi) • x
  have hchar (ω : AmbientSpace) : (Real.fourierChar (-(inner ℝ ω x)) : ℂ) =
      Complex.exp (Complex.I * (inner ℝ z ω : ℂ)) := by
    rw [Real.fourierChar_apply]
    congr 1
    have hz : inner ℝ z ω = (-2 * Real.pi) * inner ℝ ω x := by
      dsimp [z]
      rw [real_inner_smul_left, real_inner_comm x ω]
    rw [hz]
    push_cast
    ring
  have hi : Integrable (fun ω : AmbientSpace ↦ Complex.exp (Complex.I * (inner ℝ z ω : ℂ))) μ := by
    apply (integrable_const (μ := μ) (1 : ℝ)).mono' (by fun_prop)
    filter_upwards with ω
    simp [Complex.norm_exp]
  change (∫ ω, (Real.fourierChar (-(inner ℝ ω x)) : ℂ) * 1 ∂μ) = _
  simp only [mul_one, hchar]
  apply Complex.ext
  · change RCLike.re (∫ ω : AmbientSpace, Complex.exp (Complex.I *
        (inner ℝ z ω : ℂ)) ∂μ) = sphereCosineKernel μ z
    rw [← integral_re hi]
    change (∫ ω : AmbientSpace, (Complex.exp (Complex.I * (inner ℝ z ω : ℂ))).re ∂μ) = _
    simp only [Complex.exp_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re,
      Complex.I_im, Complex.ofReal_im, zero_mul, one_mul, sub_zero, Real.exp_zero,
      Complex.mul_im, zero_add, sphereCosineKernel]
  · change RCLike.im (∫ ω : AmbientSpace, Complex.exp (Complex.I *
        (inner ℝ z ω : ℂ)) ∂μ) = 0
    rw [← integral_im hi]
    change (∫ ω : AmbientSpace, (Complex.exp (Complex.I * (inner ℝ z ω : ℂ))).im ∂μ) = 0
    simpa [Complex.exp_im] using integral_sphere_sine_eq_zero hinv z

private theorem fourierIntegral_one_norm_formula {μ : Measure AmbientSpace} [IsFiniteMeasure μ]
    (hsupp : ∀ᵐ ω ∂μ, ‖ω‖ = 1)
    (hinv : ∀ e : AmbientSpace ≃ₗᵢ[ℝ] AmbientSpace, MeasurePreserving e μ μ)
    (x : AmbientSpace) (hx : x ≠ 0) :
    ‖VectorFourier.fourierIntegral Real.fourierChar μ (innerₗ AmbientSpace)
      (fun _ ↦ (1 : ℂ)) x‖ =
      μ.real univ * |Real.sin (2 * Real.pi * ‖x‖)| / (2 * Real.pi * ‖x‖) := by
  let z : AmbientSpace := (-2 * Real.pi) • x
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hz : ‖z‖ = 2 * Real.pi * ‖x‖ := by
    simp [z, norm_smul, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hzpos : 0 < ‖z‖ := by
    rw [hz]
    exact mul_pos (mul_pos (by norm_num) Real.pi_pos) (norm_pos_iff.mpr hx)
  have hformula := axisSphereCosineKernel_formula hsupp hinv ‖z‖ hzpos
  have hdiv : axisSphereCosineKernel μ (b 0) ‖z‖ = μ.real univ * Real.sin ‖z‖ / ‖z‖ := by
    apply (eq_div_iff hzpos.ne').2
    simpa only [mul_comm] using hformula
  rw [fourierIntegral_one_eq_cosine hinv, Complex.norm_real, Real.norm_eq_abs,
    sphereCosineKernel_radial hinv (b.norm_eq_one 0), hdiv]
  rw [abs_div, abs_mul]
  rw [abs_of_nonneg (measureReal_nonneg (μ := μ) (s := univ)), abs_of_pos hzpos, hz]

private def oneDensity : AmbientSpace → ℂ := fun _ ↦ 1

private lemma one_integrable : Integrable oneDensity surfaceMeasure :=
  integrable_const _

private lemma ext_cont {f : AmbientSpace → ℂ} (hf : Integrable f surfaceMeasure) :
    Continuous (extension f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hf

private lemma fourth_integrable :
    Integrable (fun x ↦ ‖extension oneDensity x‖ ^ 4) := by
  let m := surfaceMeasure.real univ
  have hm : 0 ≤ m := measureReal_nonneg
  let g : ℝ → ℝ := fun r ↦ (m / max 1 r) ^ 4
  have hg : Continuous g := by
    unfold g
    fun_prop (disch := intro x; positivity)
  have hi : Integrable (fun x : AmbientSpace ↦ g ‖x‖) := by
    rw [integrable_fun_norm_addHaar, show Module.finrank ℝ AmbientSpace = 3 by simp [AmbientSpace]]
    change IntegrableOn (fun r : ℝ ↦ r ^ 2 * g r) (Ioi 0)
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    refine IntegrableOn.union ((continuous_id.pow 2 |>.mul hg).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self) ?_
    apply IntegrableOn.congr_fun ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1)
      zero_lt_one).const_mul (m ^ 4))  _ measurableSet_Ioi
    intro r hr
    have hr' : 1 < r := hr
    have hr0 : 0 < r := by linarith
    simp only [g, max_eq_right hr'.le, Real.rpow_neg hr0.le, Real.rpow_two]
    field_simp
  refine hi.mono' ((ext_cont one_integrable).norm.pow 4).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖extension oneDensity x‖ ^ 4)]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rcases le_or_gt ‖x‖ 1 with hx | hx
  · rw [max_eq_left hx, div_one]
    simpa [oneDensity, m, extension] using
      VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar surfaceMeasure
        (innerₗ AmbientSpace) oneDensity x
  · unfold oneDensity
    rw [max_eq_right hx.le, extension, fourierIntegral_one_norm_formula
      ae_sphere_norm measurePreserving_sphere_orthogonal x (norm_pos_iff.mp (by linarith))]
    refine div_le_div₀ hm ?_ (by linarith) ?_
    · simpa [m] using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (2 * Real.pi * ‖x‖)) hm
    exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [Real.two_le_pi])

private lemma transform_product {f g : AmbientSpace → ℂ}
    (hf : Integrable f surfaceMeasure) (hg : Integrable g) (z : AmbientSpace) :
    𝓕 (fun x ↦ extension f x * g x) z =
      ∫ y, f y * 𝓕 g (y + z) ∂surfaceMeasure := by
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := innerₗ AmbientSpace) Real.continuous_fourierChar (innerSL ℝ).continuous₂
    hf ((Real.fourierIntegral_convergent_iff z).mpr hg)
  simp only [Circle.smul_def, smul_eq_mul] at h
  rw [Real.fourier_eq]
  refine Eq.trans ?_ (h.trans ?_)
  · apply integral_congr_ae
    filter_upwards with x
    simp only [extension, Circle.smul_def, smul_eq_mul]
    ring
  · apply integral_congr_ae
    filter_upwards with y
    congr 1
    rw [Real.fourier_eq, VectorFourier.fourierIntegral]
    apply integral_congr_ae
    filter_upwards with x
    simp only [LinearMap.flip_apply, inner_add_right,
      neg_add, AddChar.map_add_eq_mul, Circle.smul_def, smul_eq_mul, Circle.coe_mul, mul_assoc]
    rw [real_inner_comm y x]
    rfl

private lemma transform_conj (g : AmbientSpace → ℂ) (z : AmbientSpace) :
    𝓕 (fun x ↦ conj (g x)) z = conj (𝓕 g (-z)) := by
  rw [Real.fourier_eq', Real.fourier_eq', ← integral_conj]
  congr with x
  norm_num [smul_eq_mul, ← Complex.exp_conj]
  simp [map_ofNat]

-- Multiplying by an extension averages frequency translates. Keeping the real part
-- on the right lets this comparison survive each successive average.
private def Dominates (G g : AmbientSpace → ℂ) (c : ℝ) : Prop :=
  Integrable G ∧ Integrable g ∧ ∀ z, ‖𝓕 g z‖ ≤ c * (𝓕 G z).re

variable {G g f : AmbientSpace → ℂ} {c M : ℝ}

private lemma Dominates.conjugate (h : Dominates G g c) :
    Dominates (fun x ↦ conj (G x)) (fun x ↦ conj (g x)) c := by
  refine ⟨Complex.conjCLE.toContinuousLinearMap.integrable_comp h.1,
    Complex.conjCLE.toContinuousLinearMap.integrable_comp h.2.1, fun z ↦ ?_⟩
  simpa only [transform_conj, RCLike.norm_conj, Complex.conj_re] using h.2.2 (-z)

private lemma integrable_product (hf : Integrable f surfaceMeasure) (hg : Integrable g) :
    Integrable (fun x ↦ extension f x * g x) :=
  hg.bdd_mul (ext_cont hf).aestronglyMeasurable (ae_of_all _ fun x ↦
    VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar surfaceMeasure
      (innerₗ AmbientSpace) f x)

private lemma Dominates.extend (h : Dominates G g c) (hf : Integrable f surfaceMeasure)
    (hM : 0 ≤ M) (hb : ∀ᵐ y ∂surfaceMeasure, ‖f y‖ ≤ M) :
    Dominates (fun x ↦ extension oneDensity x * G x)
      (fun x ↦ extension f x * g x) (M * c) := by
  refine ⟨integrable_product one_integrable h.1, integrable_product hf h.2.1, fun z ↦ ?_⟩
  rw [transform_product hf h.2.1, transform_product one_integrable h.1]
  simp only [oneDensity, one_mul]
  have hc : Continuous (𝓕 G) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ h.1
  have hi : Integrable (fun y ↦ 𝓕 G (y + z)) surfaceMeasure :=
    (integrable_const (∫ x, ‖G x‖)).mono'
      (hc.comp (continuous_id.add (continuous_const (y := z)))).aestronglyMeasurable
      (ae_of_all _ fun y ↦ Real.norm_fourier_le_integral_norm G (y + z))
  rw [← RCLike.re_to_complex, ← integral_re hi, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hi.re.const_mul _)
  filter_upwards [hb] with y hy
  rw [norm_mul, mul_assoc]
  exact mul_le_mul hy (h.2.2 _) (norm_nonneg _) hM

private def weight (t : ℝ) (x : AmbientSpace) : ℝ := Real.exp (-t * ‖x‖ ^ 2)

private lemma gaussian_dominates {t : ℝ} (ht : 0 < t) :
    Dominates (fun x ↦ (weight t x : ℂ)) (fun x ↦ (weight t x : ℂ)) 1 := by
  have ht' : 0 < (t : ℂ).re := ht
  simp only [weight, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_pow]
  have hi := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add ht' 0 (0 : AmbientSpace)
  simp only [zero_mul, add_zero] at hi
  refine ⟨hi, hi, fun z ↦ ?_⟩
  rw [fourier_gaussian_innerProductSpace ht', one_mul]
  let r := (Real.pi / t) ^ (Module.finrank ℝ AmbientSpace / 2 : ℝ) *
    Real.exp (-Real.pi ^ 2 * ‖z‖ ^ 2 / t)
  have hr : 0 ≤ r := by unfold r; positivity
  have he : (r : ℂ) = (Real.pi / (t : ℂ)) ^ (Module.finrank ℝ AmbientSpace / 2 : ℂ) *
      Complex.exp (-(Real.pi : ℂ) ^ 2 * ‖z‖ ^ 2 / t) := by
    unfold r
    rw [Complex.ofReal_mul, Complex.ofReal_cpow (by positivity)]
    push_cast
    rfl
  rw [← he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, Complex.ofReal_re]

private lemma fourth_identity (a : ℂ) (b : ℝ) :
    a * (a * conj (a * (a * (b : ℂ)))) = ((b * ‖a‖ ^ 4 : ℝ) : ℂ) := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.sq_norm, Complex.ofReal_mul,
    Complex.ofReal_pow, ← Complex.mul_conj]
  simp only [map_mul, Complex.conj_ofReal]
  ring

private lemma weighted_bound (hf : Integrable f surfaceMeasure)
    (hM : 0 ≤ M) (hb : ∀ᵐ y ∂surfaceMeasure, ‖f y‖ ≤ M) {t : ℝ} (ht : 0 < t) :
    (∫⁻ x, ENNReal.ofReal (weight t x * ‖extension f x‖ ^ 4)) ≤
      ENNReal.ofReal (M ^ 4 * ∫ x, ‖extension oneDensity x‖ ^ 4) := by
  -- Conjugating after two factors gives a fourth power of the norm at frequency zero.
  have h₂ := ((gaussian_dominates ht).extend hf hM hb).extend hf hM hb
  have h := (h₂.conjugate.extend hf hM hb).extend hf hM hb
  simp only [fourth_identity] at h
  have hw (x : AmbientSpace) : 0 ≤ weight t x := (Real.exp_pos _).le
  have hi : Integrable (fun x ↦ weight t x * ‖extension f x‖ ^ 4) := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (hw _) (pow_nonneg (norm_nonneg _) 4))] using h.2.1.norm
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun x ↦ mul_nonneg (hw x) (by positivity))]
  apply ENNReal.ofReal_le_ofReal
  have hz := h.2.2 0
  simp only [Real.fourier_eq, inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul,
    integral_complex_ofReal, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs] at hz
  rw [show M * (M * (M * (M * 1))) = M ^ 4 by ring] at hz
  refine (le_abs_self _).trans (hz.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  have hle (x : AmbientSpace) : weight t x ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  have hi' : Integrable (fun x ↦ weight t x * ‖extension oneDensity x‖ ^ 4) :=
    fourth_integrable.bdd_mul (by unfold weight; fun_prop)
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hw x)]; exact hle x)
  exact integral_mono hi' fourth_integrable fun x ↦
    mul_le_of_le_one_left (by positivity) (hle x)

private lemma fourth_bound (hf : Integrable f surfaceMeasure)
    (hM : 0 ≤ M) (hb : ∀ᵐ y ∂surfaceMeasure, ‖f y‖ ≤ M) :
    (∫⁻ x, ‖extension f x‖ₑ ^ 4) ≤
      ENNReal.ofReal (M ^ 4 * ∫ x, ‖extension oneDensity x‖ ^ 4) := by
  -- Fatou removes the Gaussian without assuming integrability of the fourth power.
  let F := fun (t : ℝ) (x : AmbientSpace) ↦ ENNReal.ofReal (weight t x * ‖extension f x‖ ^ 4)
  have hc := ext_cont hf
  have hm (t : ℝ) : Measurable (F t) := by unfold F weight; fun_prop
  have hl (x : AmbientSpace) : liminf (fun t ↦ F t x) (𝓝[>] 0) = ‖extension f x‖ₑ ^ 4 := by
    have h : Continuous (fun t ↦ F t x) := by
      unfold F weight
      apply ENNReal.continuous_ofReal.comp
      fun_prop
    have h' : Tendsto (fun t ↦ F t x) (𝓝[>] 0) (𝓝 (F 0 x)) :=
      h.continuousAt.mono_left nhdsWithin_le_nhds
    rw [h'.liminf_eq]
    simp [F, weight, ENNReal.ofReal_pow (norm_nonneg _)]
  simp_rw [← hl]
  refine (lintegral_liminf_le hm).trans ?_
  apply liminf_le_of_le (by isBoundedDefault)
  intro b hb'
  obtain ⟨t, ht, hbt⟩ := (eventually_mem_nhdsWithin.and hb').exists
  exact hbt.trans (weighted_bound hf hM hb ht)

end Helpers

/--
The statement that Stein's 1967 row holds: `C₄₆ ≤ 6`.

Source: Optimization Problems `constants/46a.md` at `f2042cd6e5b4b70634ebd41b9e45282ae982ee6c`,
upper-bound row `6`: E. M. Stein (1967), as it appears in C. Fefferman, Inequalities for strongly
singular convolution operators, Acta Math. 124 (1970), 9–36.
-/
public theorem upperBoundSix_holds : upperBoundSix
    := by
  apply le_trans (b := (4 : ℝ≥0∞)) _ (by norm_num)
  apply sInf_le
  refine ⟨by norm_num, by norm_num, ?_⟩
  let A := ∫ x, ‖extension oneDensity x‖ ^ 4
  refine ⟨ENNReal.ofReal A ^ (1 / 4 : ℝ), ENNReal.rpow_lt_top_of_nonneg
    (by norm_num) ENNReal.ofReal_ne_top, ?_⟩
  intro f hf
  obtain ⟨_, _, h⟩ := upperBoundInfinity_holds
  refine ⟨(h f hf).1, ?_⟩
  have hi := hf.integrable le_top
  let M := eLpNorm f ⊤ surfaceMeasure
  have hb : ∀ᵐ y ∂surfaceMeasure, ‖f y‖ ≤ M.toReal := by
    filter_upwards [eNorm_ae_le_eLpNormEssSup f surfaceMeasure] with y hy
    have hy' : ‖f y‖ₑ ≤ M := by
      rwa [show M = _ from eLpNorm_exponent_top hf.aestronglyMeasurable]
    simpa using ENNReal.toReal_mono hf.eLpNorm_lt_top.ne hy'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (ext_cont hi).aestronglyMeasurable]
  norm_num only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  refine (ENNReal.rpow_le_rpow (fourth_bound hi ENNReal.toReal_nonneg hb)
    (by norm_num : (0 : ℝ) ≤ 1 / 4)).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hf.eLpNorm_lt_top.ne, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← ENNReal.rpow_ofNat, ← ENNReal.rpow_mul]
  norm_num [A, mul_comm]

end MathlibExt.Analysis.SphereRestrictionExponentWanted
