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

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Group.Integral

@[expose] public section

/-!
# Lower bound for the unit two-sphere restriction exponent

This file defines the Fourier extension estimate and its infimal finite
admissible exponent. It proves the lower bound using rotational invariance, a radial differential
equation, and divergence of a weighted trigonometric integral.

Frozen source: Optimization Problems `constants/46a.md` at commit
`2c1968cd520b60f1cf3cf50749f7285e800e4e15`.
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
open scoped Topology Pointwise

namespace MathlibExt.Analysis.SphereRestrictionExponentWanted

/-- Three-dimensional real Euclidean space. -/
abbrev AmbientSpace := EuclideanSpace ℝ (Fin 3)

/-- The unit two-sphere in three-dimensional Euclidean space. -/
def unitSphere : Set AmbientSpace := Metric.sphere 0 1

/-- Standard two-dimensional Euclidean Hausdorff measure restricted to the unit sphere. -/
def surfaceMeasure : Measure AmbientSpace :=
  (Measure.euclideanHausdorffMeasure 2).restrict unitSphere

/--
The Fourier extension of a complex-valued representative on the sphere, with
Mathlib's `exp (-2π i ⟨x, y⟩)` Fourier convention.
-/
def extension (f : AmbientSpace → ℂ) : AmbientSpace → ℂ :=
  VectorFourier.fourierIntegral Real.fourierChar surfaceMeasure
    (innerₗ AmbientSpace) f

/--
The global extension estimate at exponent `p`. The finite constant can depend
on `p`, but it is chosen before and uniformly over every `L∞(S²)`
representative. The integrability conjunct makes explicit that the canonical
Bochner integral is genuine for every source-domain function; it is a
conclusion, not an added restriction on the quantified functions.
-/
def ExtensionEstimate (p : ENNReal) : Prop :=
  ∃ C : ENNReal, C < ⊤ ∧ ∀ f : AmbientSpace → ℂ,
    MemLp f ⊤ surfaceMeasure →
      (∀ x : AmbientSpace,
        Integrable
          (fun y => (Real.fourierChar (-(inner ℝ y x)) : ℂ) * f y)
          surfaceMeasure) ∧
      eLpNorm (extension f) p volume ≤ C * eLpNorm f ⊤ surfaceMeasure

/-- A finite exponent in the standard normed `Lᵖ` range satisfying the extension estimate. -/
def FiniteAdmissibleExponent (p : ENNReal) : Prop :=
  p ≠ ⊤ ∧ 1 ≤ p ∧ ExtensionEstimate p

/-- The finite admissible exponents whose infimum is optimized. -/
def admissibleExponents : Set ENNReal :=
  {p | FiniteAdmissibleExponent p}

/--
The source constant `C₄₆`. Using `ENNReal` makes the infimum of an empty
admissible family equal to `∞` rather than an unrelated default real value.
-/
def restrictionExponent : ENNReal := sInf admissibleExponents

/-- The stationary-phase / constant-function row: `3 ≤ C₄₆`. -/
def lowerBoundThree : Prop := (3 : ENNReal) ≤ restrictionExponent

private theorem surfaceMeasure_finite_of_extensionEstimate (p : ENNReal)
    (hp : ExtensionEstimate p) : IsFiniteMeasure surfaceMeasure := by
  obtain ⟨_, _, h⟩ := hp
  have hInt := (h (fun _ ↦ (1 : ℂ)) (memLp_top_const 1)).1 0
  have hOne : Integrable (fun _ : AmbientSpace ↦ (1 : ℂ)) surfaceMeasure := by
    simpa using hInt
  simpa using integrable_const_iff.mp hOne

private theorem constant_extension_eLpNorm_lt_top (p : ENNReal)
    (hp : ExtensionEstimate p) : eLpNorm (extension (fun _ ↦ (1 : ℂ))) p volume < ⊤ := by
  obtain ⟨C, hC, h⟩ := hp
  have hf : MemLp (fun _ : AmbientSpace ↦ (1 : ℂ)) ⊤ surfaceMeasure := memLp_top_const 1
  exact (h _ hf).2.trans_lt (ENNReal.mul_lt_top hC hf.eLpNorm_lt_top)

private theorem lowerBoundThree_of_constant_extension_eLpNorm_eq_top
    (hdiv : IsFiniteMeasure surfaceMeasure → ∀ p : ENNReal, p ≠ ⊤ → 1 ≤ p → p < 3 →
      eLpNorm (extension (fun _ ↦ (1 : ℂ))) p volume = ⊤) : lowerBoundThree := by
  apply le_sInf
  intro p hp
  change FiniteAdmissibleExponent p at hp
  by_contra h
  have hfinite := surfaceMeasure_finite_of_extensionEstimate p hp.2.2
  have hnorm := constant_extension_eLpNorm_lt_top p hp.2.2
  rw [hdiv hfinite p hp.1 hp.2.1 (lt_of_not_ge h)] at hnorm
  exact lt_irrefl _ hnorm

private def planeProjection (x : AmbientSpace) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i ↦ x i.castSucc)

private theorem planeProjection_lipschitz : LipschitzWith 1 planeProjection := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm_sub]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [EuclideanSpace.real_norm_sq_eq, planeProjection, Fin.sum_univ_succ]
  nlinarith [sq_nonneg (x 2 - y 2)]

private theorem planeProjection_sphere_contains_ball :
    ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ planeProjection '' unitSphere := by
  intro y hy
  have hyNorm : ‖y‖ < 1 := by simpa using hy
  have hnonneg : 0 ≤ 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  let x : AmbientSpace := (EuclideanSpace.equiv (Fin 3) ℝ).symm
    ![y 0, y 1, Real.sqrt (1 - ‖y‖ ^ 2)]
  refine ⟨x, ?_, ?_⟩
  · rw [unitSphere, mem_sphere, dist_zero_right]
    apply (sq_eq_sq₀ (norm_nonneg x) zero_le_one).mp
    have hynorm := EuclideanSpace.real_norm_sq_eq y
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one, add_zero] at hynorm
    have hxnorm : ‖x‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + (Real.sqrt (1 - ‖y‖ ^ 2)) ^ 2 := by
      simp [x, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, add_assoc]
    rw [hxnorm, Real.sq_sqrt hnonneg]
    nlinarith
  · ext i
    fin_cases i <;> simp [planeProjection, x]

private theorem surfaceMeasure_ne_zero : surfaceMeasure ≠ 0 := by
  intro hzero
  have hsphere : (Measure.euclideanHausdorffMeasure 2 : Measure AmbientSpace) unitSphere = 0 := by
    have h := congrArg (fun μ : Measure AmbientSpace ↦ μ univ) hzero
    simpa [surfaceMeasure] using h
  have himage := planeProjection_lipschitz.hausdorffMeasure_image_le (by norm_num : 0 ≤ (2 : ℝ))
    unitSphere
  have heimage : (Measure.euclideanHausdorffMeasure 2 : Measure (EuclideanSpace ℝ (Fin 2)))
      (planeProjection '' unitSphere) ≤
      (Measure.euclideanHausdorffMeasure 2 : Measure AmbientSpace) unitSphere := by
    have himage' : (Measure.hausdorffMeasure 2 : Measure (EuclideanSpace ℝ (Fin 2)))
        (planeProjection '' unitSphere) ≤ (Measure.hausdorffMeasure 2 : Measure AmbientSpace)
        unitSphere := by simpa using himage
    simp only [Measure.euclideanHausdorffMeasure_def, smul_apply, ENNReal.smul_def, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left himage' zero_le
  have hb : (volume : Measure (EuclideanSpace ℝ (Fin 2))) (ball 0 1) = 0 := by
    apply le_antisymm _ bot_le
    rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume 2]
    exact (measure_mono planeProjection_sphere_contains_ball).trans (heimage.trans_eq hsphere)
  exact (isOpen_ball.measure_ne_zero volume (nonempty_ball.mpr zero_lt_one)) hb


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


private theorem sin_cos_rpow_lower_bound (p x : ℝ) (hp : 0 ≤ p) (hp4 : p ≤ 4) :
    1 ≤ 2 * (|Real.sin x| ^ p + |Real.cos x| ^ p) := by
  have hs : Real.sin x ^ 4 ≤ |Real.sin x| ^ p := by
    have h := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg (Real.sin x))
      (Real.abs_sin_le_one x) hp hp4
    simpa only [Real.rpow_ofNat, ← abs_pow,
      abs_of_nonneg (by nlinarith [sq_nonneg (Real.sin x ^ 2)] : 0 ≤ Real.sin x ^ 4)] using h
  have hc : Real.cos x ^ 4 ≤ |Real.cos x| ^ p := by
    have h := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg (Real.cos x))
      (Real.abs_cos_le_one x) hp hp4
    simpa only [Real.rpow_ofNat, ← abs_pow,
      abs_of_nonneg (by nlinarith [sq_nonneg (Real.cos x ^ 2)] : 0 ≤ Real.cos x ^ 4)] using h
  nlinarith [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.sin x ^ 2 - Real.cos x ^ 2)]

private theorem shifted_rpow_bound (q r : ℝ) (hq : -1 ≤ q) (hr : 1 < r) :
    r ^ q ≤ 2 * (r + 1 / 4) ^ q := by
  have hr0 : 0 < r := by linarith
  have hs0 : 0 < r + 1 / 4 := by linarith
  have hratio0 : 0 < r / (r + 1 / 4) := div_pos hr0 hs0
  have hratio1 : r / (r + 1 / 4) ≤ 1 := (div_le_one hs0).2 (by linarith)
  have hpow : (r / (r + 1 / 4)) ^ q ≤ (r / (r + 1 / 4)) ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hratio0 hratio1 hq
  have hratio2 : (r / (r + 1 / 4)) ^ (-1 : ℝ) ≤ 2 := by
    rw [Real.rpow_neg_one, inv_div, div_le_iff₀ hr0]
    linarith
  rw [Real.div_rpow hr0.le hs0.le] at hpow
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hs0 q)).1 (hpow.trans hratio2)

private theorem not_integrableOn_weighted_sin (p : ℝ) (hp : 0 ≤ p) (hp3 : p ≤ 3) :
    ¬ IntegrableOn (fun r : ℝ ↦ |Real.sin (2 * Real.pi * r)| ^ p * r ^ (2 - p))
      (Ioi 1) := by
  intro hsin
  let g : ℝ → ℝ := fun r ↦ |Real.sin (2 * Real.pi * r)| ^ p * r ^ (2 - p)
  have hg : IntegrableOn g (Ioi 1) := hsin
  have hshift := ((measurePreserving_add_right volume (1 / 4)).integrableOn_comp_preimage
    (measurableEmbedding_addRight _)).2 hg
  rw [Set.preimage_add_const_Ioi] at hshift
  have hshift' : IntegrableOn (fun r ↦ g (r + 1 / 4)) (Ioi 1) :=
    hshift.mono_set (Ioi_subset_Ioi (by norm_num))
  have hmajor : IntegrableOn (fun r ↦ 2 * (g r + 2 * g (r + 1 / 4))) (Ioi 1) :=
    (hg.add (hshift'.const_mul 2)).const_mul 2
  have hpower : IntegrableOn (fun r : ℝ ↦ r ^ (2 - p)) (Ioi 1) := by
    apply hmajor.mono' (by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    change 1 < r at hr
    have hr0 : 0 < r := by linarith
    have hs := shifted_rpow_bound (2 - p) r (by linarith) hr
    have htrig := sin_cos_rpow_lower_bound p (2 * Real.pi * r) hp (by linarith)
    have hangle : 2 * Real.pi * (r + 1 / 4) = 2 * Real.pi * r + Real.pi / 2 := by ring
    have hcos : |Real.cos (2 * Real.pi * r)| ^ p * r ^ (2 - p) ≤
        2 * g (r + 1 / 4) := by
      dsimp [g]
      rw [hangle, Real.sin_add_pi_div_two]
      have hc0 : 0 ≤ |Real.cos (2 * Real.pi * r)| ^ p := Real.rpow_nonneg (abs_nonneg _) _
      nlinarith [mul_le_mul_of_nonneg_left hs hc0]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hr0.le _)]
    have hweight := mul_le_mul_of_nonneg_right htrig (Real.rpow_nonneg hr0.le (2 - p))
    dsimp [g] at hcos ⊢
    nlinarith
  exact not_integrableOn_Ioi_rpow_of_neg_one_le (by linarith : -1 ≤ 2 - p) hpower
private theorem constant_extension_eLpNorm_eq_top_of_lt_three
    (hfinite : IsFiniteMeasure surfaceMeasure) (p : ENNReal) (hpTop : p ≠ ⊤)
    (hpOne : 1 ≤ p) (hpThree : p < 3) :
    eLpNorm (extension (fun _ ↦ (1 : ℂ))) p volume = ⊤ := by
  have := hfinite
  by_contra hn
  have hpZero : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hpOne)
  have hf : MemLp (extension (fun _ ↦ (1 : ℂ))) p volume :=
    (memLp_iff_eLpNorm_of_ne_zero hpZero).2 (lt_top_iff_ne_top.mpr hn)
  have hInt := hf.integrable_norm_rpow hpZero hpTop
  let c : ℝ := surfaceMeasure.real univ / (2 * Real.pi)
  have : NeZero surfaceMeasure := ⟨surfaceMeasure_ne_zero⟩
  have hmass : 0 < surfaceMeasure.real univ := measureReal_univ_pos
  have hcpos : 0 < c := div_pos hmass (mul_pos (by norm_num) Real.pi_pos)
  have hnorm (x : AmbientSpace) (hx : x ≠ 0) :
      ‖extension (fun _ ↦ (1 : ℂ)) x‖ = c * |Real.sin (2 * Real.pi * ‖x‖)| / ‖x‖ := by
    rw [extension, fourierIntegral_one_norm_formula ae_sphere_norm
      measurePreserving_sphere_orthogonal x hx]
    dsimp [c]
    field_simp
  let profile : ℝ → ℝ := fun r ↦ (c * |Real.sin (2 * Real.pi * r)| / r) ^ p.toReal
  have hradial : Integrable (fun x : AmbientSpace ↦ profile ‖x‖) volume := by
    apply hInt.congr
    filter_upwards [Measure.ae_ne volume (0 : AmbientSpace)] with x hx
    simp only [hnorm x hx, profile]
  have hdim : Module.finrank ℝ AmbientSpace = 3 := by simp [AmbientSpace]
  have hweight : IntegrableOn
      (fun r : ℝ ↦ r ^ 2 * (c * |Real.sin (2 * Real.pi * r)| / r) ^ p.toReal) (Ioi 1) := by
    have H := (integrable_fun_norm_addHaar volume (f := profile)).mp hradial
    have H' := H.mono_set (Ioi_subset_Ioi zero_le_one)
    simpa only [hdim, show 3 - 1 = 2 from rfl, smul_eq_mul, profile] using H'
  have hpReal : p.toReal ≤ 3 := by
    have H := ENNReal.toReal_mono (by norm_num : (3 : ENNReal) ≠ ⊤) hpThree.le
    simpa using H
  apply not_integrableOn_weighted_sin p.toReal ENNReal.toReal_nonneg hpReal
  apply IntegrableOn.congr_fun (hweight.const_mul (c ^ p.toReal)⁻¹) _ measurableSet_Ioi
  intro r hr
  have hrpos : 0 < r := zero_lt_one.trans hr
  dsimp only
  rw [Real.div_rpow (mul_nonneg hcpos.le (abs_nonneg _)) hrpos.le,
    Real.mul_rpow hcpos.le (abs_nonneg _), Real.rpow_sub hrpos, Real.rpow_ofNat]
  field_simp [(Real.rpow_pos_of_pos hcpos p.toReal).ne',
    (Real.rpow_pos_of_pos hrpos p.toReal).ne']

/--
**Lower Bound Three holds.** `3 ≤ C₄₆`, where `C₄₆` is the restriction exponent of the unit
two-sphere `S² ⊂ ℝ³`: the infimum, in `[0, ∞]`, of the finite exponents `p ≥ 1` for which there is a
finite constant `C` such that, for every `f ∈ L^∞(S²)`, the integral
`E f(x) = ∫_{S²} exp(-2πi⟨x, y⟩) f(y) dσ(y)` converges absolutely at every `x ∈ ℝ³` and
`‖E f‖_{L^p(ℝ³)} ≤ C ‖f‖_{L^∞(S²)}`; here `σ` is the two-dimensional Hausdorff measure on `S²`.

Source: Optimization Problems `constants/46a.md` at `f2042cd6e5b4b70634ebd41b9e45282ae982ee6c`,
lower-bound row `3`: "Stationary phase / explicit computation", "Take f=1".
-/
public theorem lowerBoundThree_holds : lowerBoundThree := by
  exact lowerBoundThree_of_constant_extension_eLpNorm_eq_top
    constant_extension_eLpNorm_eq_top_of_lt_three

end MathlibExt.Analysis.SphereRestrictionExponentWanted
