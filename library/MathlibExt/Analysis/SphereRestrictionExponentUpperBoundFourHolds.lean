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
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

@[expose] public section

/-!
# Upper bound four for the unit two-sphere restriction exponent

This module concerns `upperBoundFour_holds`.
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
open MeasureTheory Set Metric Filter
open scoped Topology Pointwise ComplexConjugate

namespace MathlibExt.Analysis.SphereRestrictionExponentWanted

/-- The Stein--Tomas row: `C₄₆ ≤ 4`. -/
def upperBoundFour : Prop := restrictionExponent ≤ (4 : ENNReal)

section Helpers

private theorem surfaceMeasure_finite : IsFiniteMeasure surfaceMeasure := by
  obtain ⟨_, _, h⟩ := upperBoundInfinity_holds
  have hInt := (h (fun _ ↦ (1 : ℂ)) (memLp_top_const 1)).1 0
  have hOne : Integrable (fun _ : AmbientSpace ↦ (1 : ℂ)) surfaceMeasure := by
    simpa using hInt
  simpa using integrable_const_iff.mp hOne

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

private theorem constant_extension_memLp_four :
    MemLp (extension (fun _ ↦ (1 : ℂ))) 4 volume := by
  let := surfaceMeasure_finite
  let F := extension (fun _ ↦ (1 : ℂ))
  have hFc : Continuous F :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (integrable_const 1)
  let v := EuclideanSpace.basisFun (Fin 3) ℝ 0
  let g : ℝ → ℝ := fun r ↦ ‖F (r • v)‖ ^ 4
  have hgc : Continuous g := by fun_prop
  let c := surfaceMeasure.real univ / (2 * Real.pi)
  have hc : 0 ≤ c := div_nonneg (measureReal_nonneg) (by positivity)
  have hformula (x : AmbientSpace) (hx : x ≠ 0) :
      ‖F x‖ = c * |Real.sin (2 * Real.pi * ‖x‖)| / ‖x‖ := by
    rw [show F x = extension (fun _ ↦ (1 : ℂ)) x from rfl, extension,
      fourierIntegral_one_norm_formula ae_sphere_norm measurePreserving_sphere_orthogonal x hx]
    dsimp [c]
    field_simp
  have htail : IntegrableOn (fun r : ℝ ↦ r ^ 2 * g r) (Ioi 1) := by
    have hmajor := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1)
      zero_lt_one).const_mul (c ^ 4)
    apply hmajor.mono' (by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hrpos : 0 < r := zero_lt_one.trans hr
    have hv : ‖v‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one 0
    have hrv : ‖r • v‖ = r := by simp [norm_smul, hv, abs_of_pos hrpos]
    have hrne : r • v ≠ 0 := norm_pos_iff.mp (hrv.symm ▸ hrpos)
    have hbound : ‖F (r • v)‖ ≤ c / r := by
      rw [hformula _ hrne, hrv]
      apply div_le_div_of_nonneg_right _ hrpos.le
      simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hc
    have hg : g r ≤ (c / r) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hbound 4
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (norm_nonneg _) _))]
    calc
      r ^ 2 * g r ≤ r ^ 2 * (c / r) ^ 4 := mul_le_mul_of_nonneg_left hg (sq_nonneg _)
      _ = c ^ 4 * r ^ (-2 : ℝ) := by
        rw [Real.rpow_neg hrpos.le, Real.rpow_ofNat]
        field_simp
  have hnear : IntegrableOn (fun r : ℝ ↦ r ^ 2 * g r) (Ioc 0 1) :=
    (show Continuous (fun r : ℝ ↦ r ^ 2 * g r) from by fun_prop).continuousOn.integrableOn_compact
      isCompact_Icc |>.mono_set Ioc_subset_Icc_self
  have hweight : IntegrableOn (fun r : ℝ ↦ r ^ 2 * g r) (Ioi 0) := by
    have h := hnear.union htail
    have hset : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := by
      ext r
      simp only [mem_union, mem_Ioc, mem_Ioi]
      constructor
      · rintro (⟨hr, _⟩ | hr)
        · exact hr
        · exact zero_lt_one.trans hr
      · intro hr
        by_cases h : r ≤ 1
        · exact Or.inl ⟨hr, h⟩
        · exact Or.inr (lt_of_not_ge h)
    rwa [hset] at h
  have hradial : Integrable (fun x : AmbientSpace ↦ g ‖x‖) volume := by
    apply (integrable_fun_norm_addHaar volume).2
    simpa [AmbientSpace, smul_eq_mul] using hweight
  have hpower : Integrable (fun x ↦ ‖F x‖ ^ 4) volume := by
    apply hradial.congr
    filter_upwards [Measure.ae_ne volume (0 : AmbientSpace)] with x hx
    have hv : ‖v‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one 0
    have hn : ‖‖x‖ • v‖ = ‖x‖ := by simp [norm_smul, hv]
    have hne : ‖x‖ • v ≠ 0 := norm_pos_iff.mp (hn.symm ▸ norm_pos_iff.mpr hx)
    dsimp [g]
    rw [hformula _ hne, hformula _ hx, hn]
  exact (integrable_norm_rpow_iff hFc.aestronglyMeasurable (by norm_num : (4 : ENNReal) ≠ 0)
    (by norm_num : (4 : ENNReal) ≠ ⊤)).mp (by simpa using hpower)

private theorem gaussian_integral_formula (b : ℝ) (hb : 0 < b) (w : AmbientSpace) :
    (∫ x : AmbientSpace, (Real.exp (-b * ‖x‖ ^ 2) : ℂ) *
      (Real.fourierChar (-(inner ℝ w x)) : ℂ)) =
        (((Real.pi / b) ^ (3 / 2 : ℝ) * Real.exp (-Real.pi ^ 2 * ‖w‖ ^ 2 / b) : ℝ) : ℂ) := by
  have h := fourier_gaussian_innerProductSpace (V := AmbientSpace)
    (show 0 < (b : ℂ).re from hb) w
  rw [Real.fourier_eq] at h
  simp only [Circle.smul_def, smul_eq_mul, real_inner_comm] at h
  have hG (x : AmbientSpace) : (Real.exp (-b * ‖x‖ ^ 2) : ℂ) =
      Complex.exp (-(b : ℂ) * (‖x‖ : ℂ) ^ 2) := by
    rw [Complex.ofReal_exp]
    push_cast
    rfl
  simp_rw [hG, mul_comm]
  rw [h]
  simp only [AmbientSpace, finrank_euclideanSpace, Fintype.card_fin]
  rw [Complex.ofReal_mul, Complex.ofReal_cpow (by positivity), Complex.ofReal_exp]
  push_cast
  rfl

private theorem gaussian_integrable (b : ℝ) (hb : 0 < b) :
    Integrable (fun x : AmbientSpace ↦ Real.exp (-b * ‖x‖ ^ 2)) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := AmbientSpace) (show 0 < (b : ℂ).re from hb) 0 0
  simpa only [mul_zero, add_zero, Complex.norm_exp, ← Complex.ofReal_pow,
    Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] using h.norm

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

private theorem gaussian_integral_swap (b : ℝ) (hb : 0 < b)
    (φ : X → AmbientSpace) (hφ : Measurable φ) (g : X → ℂ) (hg : Integrable g μ) :
    (∫ x : AmbientSpace, (Real.exp (-b * ‖x‖ ^ 2) : ℂ) *
      ∫ y, (Real.fourierChar (-(inner ℝ (φ y) x)) : ℂ) * g y ∂μ) =
      ∫ y, (∫ x : AmbientSpace, (Real.exp (-b * ‖x‖ ^ 2) : ℂ) *
        (Real.fourierChar (-(inner ℝ (φ y) x)) : ℂ)) * g y ∂μ := by
  have hG := gaussian_integrable b hb
  have hprod : Integrable (fun z : AmbientSpace × X ↦
      (Real.exp (-b * ‖z.1‖ ^ 2) : ℂ) *
      (Real.fourierChar (-(inner ℝ (φ z.2) z.1)) : ℂ) * g z.2) (volume.prod μ) := by
    apply (hG.mul_prod hg.norm).mono' _
    · filter_upwards [] with z
      simp only [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      exact le_rfl
    · have hm : Measurable (fun z : AmbientSpace × X ↦
          (Real.exp (-b * ‖z.1‖ ^ 2) : ℂ) *
          (Real.fourierChar (-(inner ℝ (φ z.2) z.1)) : ℂ)) := by
        have hchar : Measurable (fun t : ℝ ↦ (Real.fourierChar t : ℂ)) :=
          ((continuous_subtype_val : Continuous (fun z : Circle ↦ (z : ℂ))).comp
            Real.continuous_fourierChar).measurable
        exact (show Measurable (fun z : AmbientSpace × X ↦
          (Real.exp (-b * ‖z.1‖ ^ 2) : ℂ)) from by fun_prop).mul
            (hchar.comp (show Measurable (fun z : AmbientSpace × X ↦
              -(inner ℝ (φ z.2) z.1)) from by fun_prop))
      exact hm.aestronglyMeasurable.mul hg.aestronglyMeasurable.comp_snd
  simp_rw [← integral_const_mul, ← integral_mul_const]
  simpa only [mul_assoc] using integral_integral_swap (f := fun x y ↦
    (Real.exp (-b * ‖x‖ ^ 2) : ℂ) *
      (Real.fourierChar (-(inner ℝ (φ y) x)) : ℂ) * g y) hprod

private theorem gaussian_integral_bound (b : ℝ) (hb : 0 < b)
    (φ : X → AmbientSpace) (hφ : Measurable φ) (g : X → ℂ) (hg : Integrable g μ)
    (B : ℝ) (hbound : ∀ᵐ y ∂μ, ‖g y‖ ≤ B) :
    ‖∫ x : AmbientSpace, (Real.exp (-b * ‖x‖ ^ 2) : ℂ) *
      ∫ y, (Real.fourierChar (-(inner ℝ (φ y) x)) : ℂ) * g y ∂μ‖ ≤
      B * ‖∫ x : AmbientSpace, (Real.exp (-b * ‖x‖ ^ 2) : ℂ) *
        ∫ y, (Real.fourierChar (-(inner ℝ (φ y) x)) : ℂ) ∂μ‖ := by
  let K : X → ℂ := fun y ↦ ∫ x : AmbientSpace, (Real.exp (-b * ‖x‖ ^ 2) : ℂ) *
    (Real.fourierChar (-(inner ℝ (φ y) x)) : ℂ)
  have hKeq (y : X) : K y =
      (((Real.pi / b) ^ (3 / 2 : ℝ) * Real.exp (-Real.pi ^ 2 * ‖φ y‖ ^ 2 / b) : ℝ) : ℂ) :=
    gaussian_integral_formula b hb (φ y)
  have hKreal (y : X) : K y = ((K y).re : ℂ) := by rw [hKeq]; simp only [Complex.ofReal_re]
  have hKnonneg (y : X) : 0 ≤ (K y).re := by rw [hKeq]; simp only [Complex.ofReal_re]; positivity
  have hKm : Measurable K := by
    simp_rw [funext hKeq]
    fun_prop
  have hKint : Integrable K μ := by
    apply (integrable_const ((Real.pi / b) ^ (3 / 2 : ℝ))).mono' hKm.aestronglyMeasurable
    filter_upwards [] with y
    rw [hKeq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ (Real.pi / b) ^ (3 / 2 : ℝ) * 1 := by
        gcongr
        exact Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg _)) hb.le)
      _ = _ := mul_one _
  have heq : (∫ y, K y ∂μ) = ((∫ y, (K y).re ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (ae_of_all _ hKreal)
  have hn : ‖∫ y, K y ∂μ‖ = ∫ y, ‖K y‖ ∂μ := by
    rw [heq, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg hKnonneg)]
    congr 1
    funext y
    symm
    calc
      ‖K y‖ = ‖((K y).re : ℂ)‖ := congrArg norm (hKreal y)
      _ = (K y).re := by rw [Complex.norm_real, Real.norm_of_nonneg (hKnonneg y)]
  have hle : (fun y ↦ ‖K y * g y‖) ≤ᵐ[μ] (fun y ↦ B * ‖K y‖) := by
    filter_upwards [hbound] with y hy
    rw [norm_mul, mul_comm B]
    exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)
  have hi : Integrable (fun y ↦ ‖K y * g y‖) μ := by
    refine (hKint.norm.const_mul B).mono'
      (hKint.aestronglyMeasurable.mul hg.aestronglyMeasurable).norm ?_
    filter_upwards [hle] with y hy
    simpa only [Pi.mul_apply, norm_norm] using hy
  have hpoint : (∫ y, ‖K y * g y‖ ∂μ) ≤ B * ∫ y, ‖K y‖ ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono_ae hi (hKint.norm.const_mul B) hle
  have hswap := gaussian_integral_swap (μ := μ) b hb φ hφ (fun _ ↦ (1 : ℂ))
    (integrable_const (μ := μ) (1 : ℂ))
  simp only [mul_one] at hswap
  calc
    _ = ‖∫ y, K y * g y ∂μ‖ := congrArg norm (gaussian_integral_swap b hb φ hφ g hg)
    _ ≤ B * ‖∫ y, K y ∂μ‖ := by
      rw [hn]
      exact (norm_integral_le_integral_norm _).trans hpoint
    _ = _ := congrArg (fun z : ℂ ↦ B * ‖z‖) hswap.symm

private abbrev FourSources := (AmbientSpace × AmbientSpace) × (AmbientSpace × AmbientSpace)

private def fourSourceMeasure : Measure FourSources :=
  (surfaceMeasure.prod surfaceMeasure).prod (surfaceMeasure.prod surfaceMeasure)

private def fourSourceSum (y : FourSources) : AmbientSpace := y.1.1 + y.1.2 - (y.2.1 + y.2.2)

private def fourSourceWeight (f : AmbientSpace → ℂ) (y : FourSources) : ℂ :=
  (f y.1.1 * f y.1.2) * conj (f y.2.1 * f y.2.2)

private theorem fourth_power_identity (f : AmbientSpace → ℂ) (x : AmbientSpace) :
    (∫ y, (Real.fourierChar (-(inner ℝ (fourSourceSum y) x)) : ℂ) *
      fourSourceWeight f y ∂fourSourceMeasure) = ((‖extension f x‖ ^ 4 : ℝ) : ℂ) := by
  let := surfaceMeasure_finite
  let A : AmbientSpace → ℂ := fun y ↦ (Real.fourierChar (-(inner ℝ y x)) : ℂ) * f y
  have hfactor (y : FourSources) :
      (Real.fourierChar (-(inner ℝ (fourSourceSum y) x)) : ℂ) * fourSourceWeight f y =
        (A y.1.1 * A y.1.2) * conj (A y.2.1 * A y.2.2) := by
    have ha : -(inner ℝ (fourSourceSum y) x) =
        (-(inner ℝ y.1.1 x) + -(inner ℝ y.1.2 x)) +
          -(-(inner ℝ y.2.1 x) + -(inner ℝ y.2.2 x)) := by
      simp [fourSourceSum, inner_add_left, inner_sub_left]
      ring
    rw [ha, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv, Circle.coe_mul,
      Circle.coe_inv_eq_conj, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul,
      Circle.coe_mul, Circle.coe_mul]
    simp only [fourSourceWeight, A, map_mul]
    ring
  simp_rw [hfactor]
  rw [fourSourceMeasure, integral_prod_mul
    (fun y : AmbientSpace × AmbientSpace ↦ A y.1 * A y.2)
    (fun y : AmbientSpace × AmbientSpace ↦ conj (A y.1 * A y.2)),
    integral_conj, integral_prod_mul A A]
  change ((∫ y, A y ∂surfaceMeasure) * (∫ y, A y ∂surfaceMeasure)) *
    conj ((∫ y, A y ∂surfaceMeasure) * (∫ y, A y ∂surfaceMeasure)) = _
  have hE : (∫ y, A y ∂surfaceMeasure) = extension f x := rfl
  rw [hE, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_mul]
  push_cast
  ring

private theorem fourth_power_identity_one (x : AmbientSpace) :
    (∫ y, (Real.fourierChar (-(inner ℝ (fourSourceSum y) x)) : ℂ) ∂fourSourceMeasure) =
      ((‖extension (fun _ ↦ (1 : ℂ)) x‖ ^ 4 : ℝ) : ℂ) := by
  simpa [fourSourceWeight] using fourth_power_identity (fun _ ↦ (1 : ℂ)) x

private theorem gaussian_fourth_moment_bound (f : AmbientSpace → ℂ)
    (hf : Integrable f surfaceMeasure) (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ᵐ y ∂surfaceMeasure, ‖f y‖ ≤ B) (b : ℝ) (hb : 0 < b) :
    (∫ x : AmbientSpace, Real.exp (-b * ‖x‖ ^ 2) * ‖extension f x‖ ^ 4) ≤
      B ^ 4 * ∫ x : AmbientSpace,
        Real.exp (-b * ‖x‖ ^ 2) * ‖extension (fun _ ↦ (1 : ℂ)) x‖ ^ 4 := by
  let := surfaceMeasure_finite
  have : IsFiniteMeasure fourSourceMeasure := by unfold fourSourceMeasure; infer_instance
  have hi : Integrable (fourSourceWeight f) fourSourceMeasure :=
    (hf.mul_prod hf).mul_prod
      ((RCLike.conjLIE : ℂ ≃ₗᵢ[ℝ] ℂ).toContinuousLinearEquiv.integrable_comp_iff.mpr
        (hf.mul_prod hf))
  have hpair : ∀ᵐ y ∂surfaceMeasure.prod surfaceMeasure, ‖f y.1 * f y.2‖ ≤ B ^ 2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hbound,
      Measure.quasiMeasurePreserving_snd.ae hbound] with y hy1 hy2
    rw [norm_mul, pow_two]
    exact mul_le_mul hy1 hy2 (norm_nonneg _) hB
  have hquad : ∀ᵐ y ∂fourSourceMeasure, ‖fourSourceWeight f y‖ ≤ B ^ 4 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hpair,
      Measure.quasiMeasurePreserving_snd.ae hpair] with y hy1 hy2
    simp only [fourSourceWeight, norm_mul, RCLike.norm_conj]
    calc
      _ ≤ B ^ 2 * B ^ 2 := by
        simpa only [norm_mul] using mul_le_mul hy1 hy2 (norm_nonneg _) (sq_nonneg _)
      _ = B ^ 4 := by ring
  have h := gaussian_integral_bound (μ := fourSourceMeasure) b hb fourSourceSum
    (by unfold fourSourceSum; fun_prop) (fourSourceWeight f) hi (B ^ 4) hquad
  simp_rw [fourth_power_identity, fourth_power_identity_one, ← Complex.ofReal_mul,
    integral_complex_ofReal, Complex.norm_real] at h
  rwa [Real.norm_of_nonneg (integral_nonneg fun _ ↦ by positivity),
    Real.norm_of_nonneg (integral_nonneg fun _ ↦ by positivity)] at h

private theorem fourth_moment_bound (f : AmbientSpace → ℂ)
    (hf : Integrable f surfaceMeasure) (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ᵐ y ∂surfaceMeasure, ‖f y‖ ≤ B) :
    (∫⁻ x : AmbientSpace, ENNReal.ofReal (‖extension f x‖ ^ 4)) ≤
      ENNReal.ofReal (B ^ 4) * ∫⁻ x : AmbientSpace,
        ENNReal.ofReal (‖extension (fun _ ↦ (1 : ℂ)) x‖ ^ 4) := by
  let := surfaceMeasure_finite
  have hFc : Continuous (extension f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf
  have hconst : Integrable (fun x ↦ ‖extension (fun _ ↦ (1 : ℂ)) x‖ ^ 4) := by
    simpa using constant_extension_memLp_four.integrable_norm_rpow
      (by norm_num : (4 : ENNReal) ≠ 0) (by norm_num : (4 : ENNReal) ≠ ⊤)
  let q : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hq (n : ℕ) : 0 < q n := by dsimp [q]; positivity
  let P : ℕ → AmbientSpace → ℝ := fun n x ↦
    Real.exp (-q n * ‖x‖ ^ 2) * ‖extension f x‖ ^ 4
  have hPi (n : ℕ) : Integrable (P n) := by
    apply ((gaussian_integrable (q n) (hq n)).mul_const
      ((∫ y, ‖f y‖ ∂surfaceMeasure) ^ 4)).mono' (by fun_prop)
    filter_upwards [] with x
    dsimp [P]
    rw [abs_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    exact pow_le_pow_left₀ (norm_nonneg _)
      (VectorFourier.norm_fourierIntegral_le_integral_norm
        Real.fourierChar surfaceMeasure (innerₗ AmbientSpace) f x) 4
  have hcomparison (n : ℕ) : (∫ x, P n x) ≤
      B ^ 4 * ∫ x, ‖extension (fun _ ↦ (1 : ℂ)) x‖ ^ 4 := by
    apply (gaussian_fourth_moment_bound f hf B hB hbound (q n) (hq n)).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply integral_mono_of_nonneg (ae_of_all _ fun x ↦ by positivity) hconst
    filter_upwards [] with x
    apply mul_le_of_le_one_left (by positivity)
    exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hq n).le) (sq_nonneg _))
  have hPn (n : ℕ) : (∫⁻ x, ENNReal.ofReal (P n x)) ≤
      ENNReal.ofReal (B ^ 4) * ∫⁻ x, ENNReal.ofReal
        (‖extension (fun _ ↦ (1 : ℂ)) x‖ ^ 4) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hPi n)
        (ae_of_all _ fun x ↦ by dsimp [P]; positivity),
      ← ofReal_integral_eq_lintegral_ofReal hconst (ae_of_all _ fun x ↦ by positivity),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ B ^ 4)]
    exact ENNReal.ofReal_le_ofReal (hcomparison n)
  have hlim (x : AmbientSpace) : Tendsto (fun n ↦ ENNReal.ofReal (P n x)) atTop
      (𝓝 (ENNReal.ofReal (‖extension f x‖ ^ 4))) := by
    have ht : Tendsto q atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have h := ((Real.continuous_exp.tendsto _).comp
      (ht.neg.mul_const (‖x‖ ^ 2))).mul_const (‖extension f x‖ ^ 4)
    simpa [P, Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp h
  calc
    _ = ∫⁻ x, liminf (fun n ↦ ENNReal.ofReal (P n x)) atTop := by
      apply lintegral_congr
      intro x
      exact (hlim x).liminf_eq.symm
    _ ≤ liminf (fun n ↦ ∫⁻ x, ENNReal.ofReal (P n x)) atTop :=
      lintegral_liminf_le (fun n ↦ by fun_prop)
    _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall hPn)

private theorem eLpNorm_four_pow (f : AmbientSpace → ℂ)
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm f 4 volume ^ 4 = ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 4) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (4 : ENNReal) ≠ 0)
    (by norm_num : (4 : ENNReal) ≠ ⊤) hf, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

private theorem extension_estimate_four : ExtensionEstimate 4 := by
  let := surfaceMeasure_finite
  let C := eLpNorm (extension (fun _ ↦ (1 : ℂ))) 4 volume
  refine ⟨C, constant_extension_memLp_four.eLpNorm_lt_top, ?_⟩
  intro f hf
  have hi : Integrable f surfaceMeasure := hf.integrable le_top
  have hFc : Continuous (extension f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hi
  have hCc : Continuous (extension (fun _ ↦ (1 : ℂ))) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (integrable_const 1)
  let B := (eLpNorm f ⊤ surfaceMeasure).toReal
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  have hbound : ∀ᵐ y ∂surfaceMeasure, ‖f y‖ ≤ B := by
    have h := ae_le_eLpNormEssSup (f := f) (μ := surfaceMeasure)
    rw [← eLpNorm_exponent_top hf.aestronglyMeasurable] at h
    filter_upwards [h] with y hy
    have ht := ENNReal.toReal_mono hf.eLpNorm_lt_top.ne hy
    simpa [B, ← ofReal_norm] using ht
  constructor
  · intro x
    simpa only [Circle.smul_def, smul_eq_mul] using
      (Real.fourierIntegral_convergent_iff x).2 hi
  · have h := fourth_moment_bound f hi B hB hbound
    rw [← eLpNorm_four_pow _ hFc.aestronglyMeasurable,
      ← eLpNorm_four_pow _ hCc.aestronglyMeasurable, ENNReal.ofReal_pow hB,
      show ENNReal.ofReal B = eLpNorm f ⊤ surfaceMeasure from
        ENNReal.ofReal_toReal hf.eLpNorm_lt_top.ne, ← mul_pow] at h
    exact (ENNReal.pow_le_pow_left_iff (by norm_num : 4 ≠ 0)).mp (by simpa [C, mul_comm] using h)

private theorem upperBoundFour_of_extensionEstimate (h : ExtensionEstimate 4) : upperBoundFour := by
  exact sInf_le (show (4 : ENNReal) ∈ admissibleExponents from ⟨by norm_num, by norm_num, h⟩)

end Helpers

/--
The statement that the Stein--Tomas row holds: `C₄₆ ≤ 4`.

Source: Optimization Problems `constants/46a.md` at `f2042cd6e5b4b70634ebd41b9e45282ae982ee6c`,
upper-bound row `4`: P. A. Tomas, A restriction theorem for the Fourier transform, Bull. Amer. Math.
Soc. 81 (1975), no. 2, 477–478; E. M. Stein, Harmonic Analysis: Real-Variable Methods,
Orthogonality, and Oscillatory Integrals, Princeton Math. Ser. 43, Princeton University Press, 1993.
-/
public theorem upperBoundFour_holds : upperBoundFour
     := by
  exact upperBoundFour_of_extensionEstimate extension_estimate_four


end MathlibExt.Analysis.SphereRestrictionExponentWanted
