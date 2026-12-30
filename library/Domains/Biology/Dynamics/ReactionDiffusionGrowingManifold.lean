/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Manifold.Riemannian.Laplacian
public import MathlibExt.Analysis.Matrix.DeterminantDerivative
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.TangentCone.Pi
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Geometry.Manifold.ImmersionDiff
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Reaction–diffusion on a growing surface

For `t ≥ 0`, a smooth moving embedding of a compact Hausdorff surface induces the metric, and a
nondegenerate material rectangle covers the surface continuously by a smooth dilational
parametrization regular almost everywhere. For two jointly differentiable species that are `C²`
in space and satisfy the conservation laws with zero physical conormal flux, the pulled-back PDEs
hold at every regular material point and the outward conormal flux vanishes at regular points over
the physical boundary, with explicit formulas for positive-axis ellipses and isotropic disks.

## References

* [A. L. Krause, M. A. Ellis, and R. A. Van Gorder, *Influence of Curvature, Growth, and Anisotropy
  on the Evolution of Turing Patterns on Growing Manifolds*
  (§2, Eqs. 2, 4–17, 19–26)][krause2018growing]
-/

@[expose] public section

namespace WantedExt.Biology.ReactionDiffusionGrowingManifoldWanted

open Bundle Set MeasureTheory
open scoped Manifold ContDiff

abbrev Material := EuclideanSpace ℝ (Fin 2)
abbrev Ambient := EuclideanSpace ℝ (Fin 3)

noncomputable section

abbrev SurfaceMetric (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] :=
  ContMDiffRiemannianMetric (𝓡∂ 2) ∞ Material (fun p : M => TangentSpace (𝓡∂ 2) p)

/-- A material surface, with the metric induced by its time-dependent embedding.
The half-space model includes surfaces whose boundary is empty. -/
structure GrowingSurface (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] where
  metric : ℝ → SurfaceMetric M
  embedding : ℝ → M → Ambient
  smooth : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, Ambient) ∞
    (fun z => embedding z.1 z.2) (Ici 0 ×ˢ univ)
  embedded : ∀ t, 0 ≤ t → Topology.IsEmbedding (embedding t)
  induced : ∀ t, 0 ≤ t → ∀ (p : M) (w z : TangentSpace (𝓡∂ 2) p),
    (metric t).inner p w z = inner ℝ
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, Ambient) (embedding t) p w : Ambient)
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, Ambient) (embedding t) p z : Ambient)

def velocity {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    (s : GrowingSurface M) (t : ℝ) (p : M) : Ambient :=
  derivWithin (fun τ => s.embedding τ p) (Ici 0) t

/-- Surface divergence is the tangent trace of the ambient-valued field's differential;
the field may have a normal component. -/
def surfaceDivergence {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    (s : GrowingSurface M) (t : ℝ) (W : M → Ambient) (p : M) : ℝ :=
  letI : RiemannianBundle (fun p : M => TangentSpace (𝓡∂ 2) p) :=
    ⟨(s.metric t).toRiemannianMetric⟩
  let b := stdOrthonormalBasis ℝ (TangentSpace (𝓡∂ 2) p)
  ∑ i, inner ℝ (mvfderiv (𝓡∂ 2) W p (b i))
    (mvfderiv (𝓡∂ 2) (s.embedding t) p (b i))

def surfaceGradient {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    (s : GrowingSurface M) (h : ℝ → Ambient → ℝ) (t : ℝ) (p : M) : Ambient :=
  letI : RiemannianBundle (fun p : M => TangentSpace (𝓡∂ 2) p) :=
    ⟨(s.metric t).toRiemannianMetric⟩
  mvfderiv (𝓡∂ 2) (s.embedding t) p
    (Manifold.riemannianGradient (𝓡∂ 2) (fun q => h t (s.embedding t q)) p)

def surfaceLaplacian {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    (s : GrowingSurface M) (h : ℝ → Ambient → ℝ) (t : ℝ) (p : M) : ℝ :=
  letI : RiemannianBundle (fun p : M => TangentSpace (𝓡∂ 2) p) :=
    ⟨(s.metric t).toRiemannianMetric⟩
  Manifold.laplacian (𝓡∂ 2) (fun q => h t (s.embedding t q)) p

def tangentProjection {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    (s : GrowingSurface M) (t : ℝ) (p : M) (w : Ambient) : Ambient :=
  letI : RiemannianBundle (fun p : M => TangentSpace (𝓡∂ 2) p) :=
    ⟨(s.metric t).toRiemannianMetric⟩
  let b := stdOrthonormalBasis ℝ (TangentSpace (𝓡∂ 2) p)
  ∑ i, inner ℝ w (mvfderiv (𝓡∂ 2) (s.embedding t) p (b i)) •
    mvfderiv (𝓡∂ 2) (s.embedding t) p (b i)

/-- Eulerian differentiation on a moving surface follows its normal velocity: for an ambient
extension h it is the time derivative of h at the surface point plus the derivative of h along
the normal part of the surface velocity. -/
def eulerianDerivative {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    (s : GrowingSurface M) (h : ℝ → Ambient → ℝ) (t : ℝ) (p : M) : ℝ :=
  derivWithin (fun τ => h τ (s.embedding t p)) (Ici 0) t +
    fderiv ℝ (h t) (s.embedding t p)
      (velocity s t p - tangentProjection s t p (velocity s t p))

/-- Unit outward conormals are tangent vectors orthogonal to the boundary tangent line.
The first coordinate of a half-space chart points inward. -/
def IsUnitOutwardConormal {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    (m : SurfaceMetric M) (p : M) (n : TangentSpace (𝓡∂ 2) p) : Prop :=
  letI : RiemannianBundle (fun p : M => TangentSpace (𝓡∂ 2) p) :=
    ⟨m.toRiemannianMetric⟩
  let C := mvfderiv (𝓡∂ 2) (extChartAt (𝓡∂ 2) p) p
  (𝓡∂ 2).IsBoundaryPoint p ∧ ‖n‖ = 1 ∧ C n 0 < 0 ∧
    ∀ w, C w 0 = 0 → inner ℝ n w = 0

def spatialDerivative (h : Material → ℝ) (i : Fin 2) (x : Material) : ℝ :=
  fderiv ℝ h x (EuclideanSpace.single i 1)

def metricTensor (X : ℝ → Material → Ambient) (t : ℝ) (x : Material) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => inner ℝ (fderiv ℝ (X t) x (EuclideanSpace.single i 1))
    (fderiv ℝ (X t) x (EuclideanSpace.single j 1))

def areaDensity (X : ℝ → Material → Ambient) (t : ℝ) (x : Material) : ℝ :=
  Real.sqrt |(metricTensor X t x).det|

def dilution (X : ℝ → Material → Ambient) (t : ℝ) (x : Material) : ℝ :=
  derivWithin (fun τ => Real.log (areaDensity X τ x)) (Ici 0) t

def pullback (X : ℝ → Material → Ambient) (h : ℝ → Ambient → ℝ)
    (t : ℝ) (x : Material) : ℝ := h t (X t x)

def coordinateDiffusion (X : ℝ → Material → Ambient) (h : Material → ℝ)
    (t : ℝ) (x : Material) : ℝ :=
  (1 / areaDensity X t x) * ∑ i : Fin 2, ∑ j : Fin 2,
    spatialDerivative (fun y => areaDensity X t y *
      (metricTensor X t y)⁻¹ i j * spatialDerivative h j y) i x

/-- Pull back the physical conormal covector and normalize in the material plane. -/
def coordinateNormal (X : ℝ → Material → Ambient) (t : ℝ) (x : Material)
    (n : Ambient) : Material :=
  let a : Material := WithLp.toLp 2 (fun i =>
    inner ℝ n (fderiv ℝ (X t) x (EuclideanSpace.single i 1)))
  (‖a‖⁻¹ : ℝ) • a

def coordinateFlux (X : ℝ → Material → Ambient) (h : Material → ℝ)
    (t : ℝ) (x ν : Material) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, ν i * (metricTensor X t x)⁻¹ i j *
    spatialDerivative h j x

def ClassicalSpecies (h : ℝ → Ambient → ℝ) : Prop :=
  DifferentiableOn ℝ (fun z : ℝ × Ambient => h z.1 z.2) (Ici 0 ×ˢ univ) ∧
    ∀ t, 0 ≤ t → ContDiff ℝ 2 (h t)

def ellipse (A B : ℝ → ℝ) (t : ℝ) (x : Material) : Ambient :=
  WithLp.toLp 2 ![A t * x 0 * Real.cos (x 1), B t * x 0 * Real.sin (x 1), 0]

def cartesianEllipse (A B : ℝ → ℝ) (t : ℝ) (x : Material) : Ambient :=
  WithLp.toLp 2 ![A t * x 0, B t * x 1, 0]

def axisDilution (A B : ℝ → ℝ) (t : ℝ) : ℝ :=
  derivWithin A (Ici 0) t / A t + derivWithin B (Ici 0) t / B t

def rectangle (a b : Material) : Set Material :=
  {x | ∀ i, a i ≤ x i ∧ x i ≤ b i}

def unitDisk : Set Material := {x | x 0 ^ 2 + x 1 ^ 2 ≤ 1}

theorem hasDerivAt_log_area (G : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ)
    (hG : DifferentiableAt ℝ G t) (hdet : (G t).det ≠ 0) :
    HasDerivAt (fun τ => Real.log (Real.sqrt |(G τ).det|))
      (Matrix.trace ((G t).adjugate * deriv G t) / (2 * (G t).det)) t := by
  have hd : DifferentiableAt ℝ (fun τ => (G τ).det) t :=
    DifferentiableAt.matrix_det (fun i j =>
      differentiableAt_pi.mp (differentiableAt_pi.mp hG i) j)
  have hj := hd.hasDerivAt.congr_deriv
    (Matrix.deriv_det_eq_trace_adjugate_mul G t hG)
  have hl := (hj.log hdet).div_const 2
  simpa only [Real.log_sqrt (abs_nonneg _), Real.log_abs, div_div, mul_comm] using hl

section

open Filter VectorField
open scoped Topology Matrix

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]

/- Material differentiation -/

private theorem embedding_space_smooth (s : GrowingSurface M) (t : ℝ) (ht : 0 ≤ t) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, Ambient) ∞ (s.embedding t) :=
  s.smooth.comp_contMDiff (f := fun p : M => (t, p)) (contMDiff_const.prodMk contMDiff_id)
    (fun _ => ⟨ht, trivial⟩)

private theorem embedding_time_smooth (s : GrowingSurface M) (p : M) :
    ContDiffOn ℝ ∞ (fun τ => s.embedding τ p) (Ici 0) :=
  (s.smooth.comp (f := fun t : ℝ => (t, p))
    (contMDiffOn_id.prodMk contMDiffOn_const) (fun _ ht => ⟨ht, trivial⟩)).contDiffOn

/-- If `X` is smooth on `[0, ∞) × Material` and `t ≥ 0`, then the time slice `X t` is smooth. -/
private theorem slice_smooth {X : ℝ → Material → Ambient}
    (hX : ContDiffOn ℝ ∞ (fun z : ℝ × Material => X z.1 z.2) (Ici 0 ×ˢ univ)) {t : ℝ} (ht : 0 ≤ t) :
    ContDiff ℝ ∞ (X t) :=
  hX.comp_contDiff (f := fun y : Material => (t, y)) (contDiff_const.prodMk contDiff_id)
    fun _ => ⟨ht, trivial⟩

omit [IsManifold (𝓡∂ 2) ∞ M] in
/-- Chain rule along a material map `χ` differentiable within `S` at `x`, where `S` has unique
derivatives at `x`, for a normed-space-valued map `g` on `M` differentiable at `χ x`. -/
private theorem fderivWithin_comp_coord {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : M → V} {χ : Material → M} {S : Set Material} {x : Material}
    (hg : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, V) g (χ x))
    (hχ : MDifferentiableWithinAt 𝓘(ℝ, Material) (𝓡∂ 2) χ S x) (hS : UniqueDiffWithinAt ℝ S x)
    (w : Material) : fderivWithin ℝ (g ∘ χ) S x w = mvfderiv (𝓡∂ 2) g (χ x)
      (mfderivWithin 𝓘(ℝ, Material) (𝓡∂ 2) χ S x ((NormedSpace.fromTangentSpace x).symm w)) := by
  have h := mvfderiv_comp_mfderivWithin x hg hχ hS.uniqueMDiffWithinAt
  rw [mvfderivWithin_eq_fderivWithin] at h
  exact congrArg (fun A : TangentSpace 𝓘(ℝ, Material) x →L[ℝ] V =>
    A ((NormedSpace.fromTangentSpace x).symm w)) h

/-- Chain rule along the embedding at a time `t ≥ 0`, for a classical species `h`. -/
private theorem species_chain (s : GrowingSurface M) {t : ℝ} (ht : 0 ≤ t)
    {h : ℝ → Ambient → ℝ} (hh : ClassicalSpecies h) (p : M) (w : TangentSpace (𝓡∂ 2) p) :
    mvfderiv (𝓡∂ 2) (fun q => h t (s.embedding t q)) p w =
      fderiv ℝ (h t) (s.embedding t p) (mvfderiv (𝓡∂ 2) (s.embedding t) p w) := by
  have hc := mvfderiv_comp_apply p (((hh.2 t ht).differentiable (by decide) _).mdifferentiableAt)
    ((embedding_space_smooth s t ht).mdifferentiable (by simp) p) w
  rw [mvfderiv_eq_fderiv] at hc
  exact hc

private theorem velocity_eq (s : GrowingSurface M) {p : M} {x : Material}
    {X : ℝ → Material → Ambient} (h : ∀ τ, 0 ≤ τ → X τ x = s.embedding τ p)
    {t : ℝ} (ht : 0 ≤ t) : velocity s t p = derivWithin (fun τ => X τ x) (Ici 0) t :=
  derivWithin_congr (fun τ hτ => (h τ hτ).symm) (h t ht).symm

private theorem time_chain (h : ℝ → Ambient → ℝ) (hh : ClassicalSpecies h)
    (c : ℝ → Ambient) {t : ℝ} (ht : 0 ≤ t) (hc : DifferentiableWithinAt ℝ c (Ici 0) t) :
    derivWithin (fun τ => h τ (c τ)) (Ici 0) t =
      derivWithin (fun τ => h τ (c t)) (Ici 0) t + fderiv ℝ (h t) (c t) (derivWithin c (Ici 0) t) :=
        by
  let W := Ici (0 : ℝ) ×ˢ (univ : Set Ambient)
  let L := fderivWithin ℝ (fun z : ℝ × Ambient => h z.1 z.2) W (t, c t)
  have hL : HasFDerivWithinAt (fun z : ℝ × Ambient => h z.1 z.2) L W (t, c t) :=
    (hh.1 (t, c t) ⟨ht, trivial⟩).hasFDerivWithinAt
  have hd := uniqueDiffOn_Ici 0 t ht
  have htotal : derivWithin (fun τ => h τ (c τ)) (Ici 0) t = L (1, derivWithin c (Ici 0) t) :=
    (hL.comp_hasDerivWithinAt (f := fun τ => (τ, c τ)) t
      (HasDerivWithinAt.prodMk (hasDerivWithinAt_id t (Ici 0)) hc.hasDerivWithinAt)
      (fun _ hτ => ⟨hτ, trivial⟩)).derivWithin hd
  have hpartial : derivWithin (fun τ => h τ (c t)) (Ici 0) t = L (1, 0) :=
    (hL.comp_hasDerivWithinAt (f := fun τ => (τ, c t)) t
      (HasDerivWithinAt.prodMk (hasDerivWithinAt_id t (Ici 0)) (hasDerivWithinAt_const t (Ici 0)
        (c t)))
      (fun _ hτ => ⟨hτ, trivial⟩)).derivWithin hd
  have hspace : HasFDerivAt (h t) (L.comp (ContinuousLinearMap.inr ℝ ℝ Ambient)) (c t) := by
    apply hasFDerivWithinAt_univ.mp
    exact hL.comp (f := fun y => (t, y)) (c t) (hasFDerivAt_prodMk_right t (c t)).hasFDerivWithinAt
      (fun _ _ => ⟨ht, trivial⟩)
  rw [htotal, hpartial, hspace.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply,
    ← map_add]
  simp

private theorem paired_gradient (s : GrowingSurface M) {t : ℝ} (ht : 0 ≤ t)
    (h : ℝ → Ambient → ℝ) (hh : ClassicalSpecies h) (p : M) (w : Ambient) :
    inner ℝ w (surfaceGradient s h t p) =
      fderiv ℝ (h t) (s.embedding t p) (tangentProjection s t p w) := by
  let metricBundle : RiemannianBundle (fun p : M => TangentSpace (𝓡∂ 2) p) :=
    ⟨(s.metric t).toRiemannianMetric⟩
  let b := stdOrthonormalBasis ℝ (TangentSpace (𝓡∂ 2) p)
  let e := mvfderiv (𝓡∂ 2) (s.embedding t) p
  let z := Manifold.riemannianGradient (𝓡∂ 2) (fun q => h t (s.embedding t q)) p
  let D := fderiv ℝ (h t) (s.embedding t p)
  change inner ℝ w (e z) = D (∑ i, inner ℝ w (e (b i)) • e (b i))
  have hinner (i) : inner ℝ (b i) z = D (e (b i)) := by
    rw [real_inner_comm, show inner ℝ z (b i) = _ from
      Manifold.inner_riemannianGradient (𝓡∂ 2) (fun q => h t (s.embedding t q)) p (b i)]
    exact species_chain s ht hh p (b i)
  conv_lhs => rw [← b.sum_repr' z, map_sum, inner_sum]
  simp only [hinner, map_smul, real_inner_smul_right, map_sum, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem material_derivative (s : GrowingSurface M) {p : M} {x : Material}
    {X : ℝ → Material → Ambient} (hparam : ∀ τ, 0 ≤ τ → X τ x = s.embedding τ p)
    (h : ℝ → Ambient → ℝ) (hh : ClassicalSpecies h) {t : ℝ} (ht : 0 ≤ t) :
    derivWithin (fun τ => pullback X h τ x) (Ici 0) t = eulerianDerivative s h t p +
      inner ℝ (velocity s t p) (surfaceGradient s h t p) := by
  have hcongr : derivWithin (fun τ => pullback X h τ x) (Ici 0) t =
      derivWithin (fun τ => h τ (s.embedding τ p)) (Ici 0) t :=
    derivWithin_congr (fun τ hτ => congrArg (h τ) (hparam τ hτ)) (congrArg (h t) (hparam t ht))
  rw [hcongr, time_chain h hh (fun τ => s.embedding τ p) ht
    ((embedding_time_smooth s p).differentiableOn (by simp) t ht), paired_gradient s ht h hh]
  simp only [eulerianDerivative, velocity, map_sub]
  abel

/- Regular coordinates on a closed material domain -/

private theorem embedding_injective_differential (s : GrowingSurface M) {t : ℝ} (ht : 0 ≤ t)
    (p : M) : Function.Injective (mvfderiv (𝓡∂ 2) (s.embedding t) p) := by
  let metricBundle : RiemannianBundle (fun p : M => TangentSpace (𝓡∂ 2) p) :=
    ⟨(s.metric t).toRiemannianMetric⟩
  intro v w hvw
  have h0 : mvfderiv (𝓡∂ 2) (s.embedding t) p (v - w) = 0 := by rw [map_sub, hvw, sub_self]
  have hinner : inner ℝ (v - w) (v - w) = inner ℝ (mvfderiv (𝓡∂ 2) (s.embedding t) p (v - w))
      (mvfderiv (𝓡∂ 2) (s.embedding t) p (v - w)) := s.induced t ht p _ _
  rw [h0, inner_zero_right, inner_self_eq_zero] at hinner
  exact sub_eq_zero.mp hinner

private theorem coord_mdifferentiable (s : GrowingSurface M) {t : ℝ} (ht : 0 ≤ t)
    {S : Set Material} {x : Material} (hx : x ∈ S) {χ : Material → M} {X : Material → Ambient}
    (hχ : ContinuousWithinAt χ S x) (hX : DifferentiableWithinAt ℝ X S x)
    (hparam : EqOn (s.embedding t ∘ χ) X S) :
    MDifferentiableWithinAt 𝓘(ℝ, Material) (𝓡∂ 2) χ S x := by
  let c := extChartAt (𝓡∂ 2) (χ x)
  let E := writtenInExtChartAt (𝓡∂ 2) 𝓘(ℝ, Ambient) (χ x) (s.embedding t)
  let D := fderivWithin ℝ E (range (𝓡∂ 2)) (c (χ x))
  have he' := (embedding_space_smooth s t ht).mdifferentiable (by simp) (χ x)
  have hD : HasFDerivWithinAt E D (range (𝓡∂ 2)) (c (χ x)) :=
    he'.differentiableWithinAt_writtenInExtChartAt.hasFDerivWithinAt
  have hDI : Function.Injective D := by
    have hi := embedding_injective_differential s ht (χ x)
    rw [he'.mvfderiv] at hi
    exact hi
  obtain ⟨L, hL⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hDI
  have hcont : Tendsto (c ∘ χ) (𝓝[S] x) (𝓝[range (𝓡∂ 2)] (c (χ x))) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨(continuousAt_extChartAt _).comp_continuousWithinAt hχ, .of_forall fun y =>
      mem_range_self _⟩
  have hEq : E ∘ (c ∘ χ) =ᶠ[𝓝[S] x] X := by
    filter_upwards [self_mem_nhdsWithin, hχ.preimage_mem_nhdsWithin
      ((isOpen_extChartAt_source (I := 𝓡∂ 2) (χ x)).mem_nhds (mem_extChartAt_source
        (χ x)))] with y hy hyc
    change s.embedding t (c.symm (c (χ y))) = X y
    rw [c.left_inv hyc]
    exact hparam hy
  apply mdifferentiableWithinAt_iff_target.mpr
  exact ⟨hχ, (hD.of_comp_of_leftInverse hcont hX.hasFDerivWithinAt hEq hL
    hx).differentiableWithinAt.mdifferentiableWithinAt⟩

/-- A material rectangle is a product of closed intervals, read in coordinates. -/
private theorem rectangle_eq_preimage (a b : Material) : rectangle a b =
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ) ⁻¹' univ.pi fun i => Icc (a i) (b i) := by
  ext x
  exact ⟨fun h i _ => h i, fun h i => h i trivial⟩

private theorem convex_rectangle (a b : Material) : Convex ℝ (rectangle a b) := by
  rw [rectangle_eq_preimage]
  exact (convex_pi fun i _ => convex_Icc (a i) (b i)).linear_preimage
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).toLinearMap

private theorem uniqueDiffOn_rectangle {a b : Material} (hab : ∀ i, a i < b i) :
    UniqueDiffOn ℝ (rectangle a b) := by
  rw [rectangle_eq_preimage]
  exact (ContinuousLinearEquiv.uniqueDiffOn_preimage_iff _).mpr
    (UniqueDiffOn.univ_pi fun i => uniqueDiffOn_Icc (hab i))

/-- At `t ≥ 0`, let `χ` be continuous within `S` at `x ∈ S`, where `S` has unique derivatives, and
let `X` be differentiable at `x`, agree with the embedded `χ` on `S`, and have injective derivative
at `x`. Then the derivative of `χ` within `S` at `x` is a linear equivalence `J` onto the tangent
plane, and the derivative of `X` at `x` is `J` followed by the differential of the embedding. -/
private theorem coordinate_frame (s : GrowingSurface M) {t : ℝ} (ht : 0 ≤ t)
    {S : Set Material} {x : Material} (hx : x ∈ S) (hS : UniqueDiffWithinAt ℝ S x)
    {χ : Material → M} {X : Material → Ambient} (hχ : ContinuousWithinAt χ S x)
    (hX : DifferentiableAt ℝ X x) (hparam : EqOn (s.embedding t ∘ χ) X S)
    (hreg : Function.Injective (fderiv ℝ X x)) :
    ∃ J : Material ≃L[ℝ] TangentSpace (𝓡∂ 2) (χ x),
      (∀ w, J w = mfderivWithin 𝓘(ℝ, Material) (𝓡∂ 2) χ S x
        ((NormedSpace.fromTangentSpace x).symm w)) ∧
      ∀ w, fderiv ℝ X x w = mvfderiv (𝓡∂ 2) (s.embedding t) (χ x) (J w) := by
  let J := (mfderivWithin 𝓘(ℝ, Material) (𝓡∂ 2) χ S x) ∘L
    (NormedSpace.fromTangentSpace x).symm.toContinuousLinearMap
  have hfac (w) : fderiv ℝ X x w = mvfderiv (𝓡∂ 2) (s.embedding t) (χ x) (J w) := by
    rw [← hX.fderivWithin hS, ← fderivWithin_congr hparam (hparam hx)]
    exact fderivWithin_comp_coord ((embedding_space_smooth s t ht).mdifferentiable (by simp) _)
      (coord_mdifferentiable s ht hx hχ hX.differentiableWithinAt hparam) hS w
  have hj : Function.Injective J := fun z w h => hreg (by rw [hfac, hfac, h])
  exact ⟨(LinearEquiv.ofBijective J.toLinearMap ⟨hj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := J.toLinearMap) rfl).mp hj⟩).toContinuousLinearEquiv, fun _ => rfl, hfac⟩

/- Outward conormals and the inverse Gram matrix -/

private theorem coordinate_inward {S : Set Material} (hconv : Convex ℝ S)
    {χ : Material → M} {x y : Material} (hx : x ∈ S) (hy : y ∈ S) (hS : UniqueDiffWithinAt ℝ S x)
    (hχ : MDifferentiableWithinAt 𝓘(ℝ, Material) (𝓡∂ 2) χ S x)
    (hp : (𝓡∂ 2).IsBoundaryPoint (χ x)) :
    0 ≤ mvfderiv (𝓡∂ 2) (extChartAt (𝓡∂ 2) (χ x)) (χ x)
      (mfderivWithin 𝓘(ℝ, Material) (𝓡∂ 2) χ S x
        ((NormedSpace.fromTangentSpace x).symm (y - x))) 0 := by
  let c := extChartAt (𝓡∂ 2) (χ x)
  let π₀ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
  have hone : (c (χ x)) 0 = 0 := by
    simpa only [ModelWithCorners.IsBoundaryPoint, frontier_range_modelWithCornersEuclideanHalfSpace,
      mem_ofPred_eq, eq_comm] using hp
  have hmin : IsMinOn (fun z => π₀ (c (χ z))) S x := by
    intro z _
    change c (χ x) 0 ≤ c (χ z) 0
    rw [hone]
    exact ((chartAt (EuclideanHalfSpace 2) (χ x)) (χ z)).property
  have hc := (mdifferentiableWithinAt_iff_target.mp hχ).2.differentiableWithinAt
  have hπ := π₀.hasFDerivAt.comp_hasFDerivWithinAt x hc.hasFDerivWithinAt
  have hin := hmin.isLocalMinOn.hasFDerivWithinAt_nonneg hπ
    (sub_mem_posTangentConeAt_of_segment_subset (hconv.segment_subset hx hy))
  have h := fderivWithin_comp_coord (mdifferentiableAt_extChartAt (I := 𝓡∂ 2)
    (mem_chart_source (EuclideanHalfSpace 2) (χ x))) hχ hS (y - x)
  exact (congrArg (fun z : Material => 0 ≤ z 0) h).mp hin

private theorem normal_eq_adjoint (X : ℝ → Material → Ambient) (t : ℝ) (x : Material)
    (N : Ambient) : coordinateNormal X t x N =
      ‖(fderiv ℝ (X t) x).adjoint N‖⁻¹ • (fderiv ℝ (X t) x).adjoint N := by
  let D := fderiv ℝ (X t) x
  have h : (WithLp.toLp 2 (fun i => inner ℝ N (D (EuclideanSpace.single i 1))) : Material) =
      D.adjoint N := by
    ext i
    change inner ℝ N (D (EuclideanSpace.single i 1)) = D.adjoint N i
    rw [← D.adjoint_inner_left]
    simp [EuclideanSpace.inner_single_right]
  unfold coordinateNormal
  change ‖(WithLp.toLp 2 _ : Material)‖⁻¹ • _ = ‖D.adjoint N‖⁻¹ • D.adjoint N
  rw [h]

private theorem conormal_pairing_nonpos (m : SurfaceMetric M) {p : M}
    {n w : TangentSpace (𝓡∂ 2) p} (hn : IsUnitOutwardConormal m p n)
    (hw : 0 ≤ mvfderiv (𝓡∂ 2) (extChartAt (𝓡∂ 2) p) p w 0) :
    m.inner p n w ≤ 0 := by
  let metricBundle : RiemannianBundle (fun p : M => TangentSpace (𝓡∂ 2) p) :=
    ⟨m.toRiemannianMetric⟩
  let C := mvfderiv (𝓡∂ 2) (extChartAt (𝓡∂ 2) p) p
  obtain ⟨_, hn₁, hneg, horth⟩ := hn
  change C n 0 < 0 at hneg
  change 0 ≤ C w 0 at hw
  let r := C w 0 / C n 0
  have hker : C (w - r • n) 0 = 0 := by
    rw [map_sub, map_smul]
    change C w 0 - r * C n 0 = 0
    rw [div_mul_cancel₀ _ hneg.ne, sub_self]
  have H := horth (w - r • n) hker
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn₁, one_pow,
    mul_one] at H
  exact (sub_eq_zero.mp H).le.trans (div_nonpos_of_nonneg_of_nonpos hw hneg.le)

set_option backward.isDefEq.respectTransparency false in
open scoped Matrix.Norms.Elementwise in
private theorem normalized_outward_on (s : GrowingSurface M) {S₀ : Set Material}
    (hS₀ : UniqueDiffOn ℝ S₀) (hconv : Convex ℝ S₀) {χ : Material → M} (hχ : ContinuousOn χ S₀)
    {X : ℝ → Material → Ambient} {t : ℝ} (ht : 0 ≤ t) {x : Material} (hx : x ∈ S₀)
    (hparam : EqOn (s.embedding t ∘ χ) (X t) S₀) (hX : DifferentiableAt ℝ (X t) x)
    (hreg : Function.Injective (fderiv ℝ (X t) x)) {n : TangentSpace (𝓡∂ 2) (χ x)}
    (hn : IsUnitOutwardConormal (s.metric t) (χ x) n) :
    let N := mvfderiv (𝓡∂ 2) (s.embedding t) (χ x) n
    let ν := coordinateNormal X t x N
    ‖ν‖ = 1 ∧ ∀ y ∈ S₀, inner ℝ ν (y - x) ≤ 0 := by
  let metricBundle : RiemannianBundle (fun p : M => TangentSpace (𝓡∂ 2) p) :=
    ⟨(s.metric t).toRiemannianMetric⟩
  let E := mvfderiv (𝓡∂ 2) (s.embedding t) (χ x)
  let D := fderiv ℝ (X t) x
  have hS := hS₀ x hx
  obtain ⟨J, hJ, hfac⟩ := coordinate_frame s ht hx hS (hχ x hx) hX hparam hreg
  have hinner (z) : inner ℝ (D.adjoint (E n)) z = inner ℝ n (J z) := by
    rw [D.adjoint_inner_left, hfac]
    exact (s.induced t ht (χ x) n (J z)).symm
  have hne : D.adjoint (E n) ≠ 0 := by
    intro hzero
    have he := hinner (J.symm n)
    rw [hzero, inner_zero_left, J.apply_symm_apply, real_inner_self_eq_norm_sq, hn.2.1] at he
    norm_num at he
  dsimp only
  rw [normal_eq_adjoint]
  change ‖‖D.adjoint (E n)‖⁻¹ • D.adjoint (E n)‖ = 1 ∧ _
  refine ⟨by simp [norm_smul, hne], ?_⟩
  intro y hy
  rw [real_inner_smul_left, hinner, hJ]
  apply mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _))
  exact conormal_pairing_nonpos (s.metric t) hn (coordinate_inward hconv hx hy hS
    (coord_mdifferentiable s ht hx (hχ x hx) hX.differentiableWithinAt hparam) hn.1)

private theorem det_metric_ne {X : ℝ → Material → Ambient} {t : ℝ} {x : Material}
    (hreg : Function.Injective (fderiv ℝ (X t) x)) : (metricTensor X t x).det ≠ 0 := by
  change (Matrix.gram ℝ (fun i : Fin 2 => fderiv ℝ (X t) x (EuclideanSpace.single i 1))).det ≠ 0
  apply Matrix.det_gram_ne_zero_iff_linearIndependent.mpr
  have he := (EuclideanSpace.orthonormal_single (ι := Fin 2) (𝕜 := ℝ)).linearIndependent
  exact he.map' (fderiv ℝ (X t) x).toLinearMap (LinearMap.ker_eq_bot.mpr hreg)

private theorem expand_material (z : Material) :
    ∑ i, z i • EuclideanSpace.single i (1 : ℝ) = z := by
  simpa using (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr z

private theorem solve_gram {X : ℝ → Material → Ambient} {t : ℝ} {x : Material}
    (hreg : Function.Injective (fderiv ℝ (X t) x)) {z : Material} {b : Fin 2 → ℝ}
    (hb : ∀ i, b i = inner ℝ (fderiv ℝ (X t) x (EuclideanSpace.single i 1)) (fderiv ℝ (X t) x z)) :
    (metricTensor X t x)⁻¹ *ᵥ b = WithLp.ofLp z := by
  have hf : metricTensor X t x *ᵥ WithLp.ofLp z = b := by
    ext i
    rw [hb i]
    conv_rhs => arg 3; rw [← expand_material z, map_sum]
    simp only [Matrix.mulVec, dotProduct, metricTensor, inner_sum, map_smul, real_inner_smul_right,
      mul_comm]
  rw [← hf, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
    (det_metric_ne hreg)), Matrix.one_mulVec]

private theorem coordinate_flux_pairing {X : ℝ → Material → Ambient} {t : ℝ} {x : Material}
    (hreg : Function.Injective (fderiv ℝ (X t) x)) {z : Material} {h : Material → ℝ} (N : Ambient)
    (hb : ∀ i, spatialDerivative h i x = inner ℝ (fderiv ℝ (X t) x (EuclideanSpace.single i 1))
      (fderiv ℝ (X t) x z)) :
    coordinateFlux X h t x (coordinateNormal X t x N) =
      ‖(fderiv ℝ (X t) x).adjoint N‖⁻¹ * inner ℝ N (fderiv ℝ (X t) x z) := by
  let ν := coordinateNormal X t x N
  have hz := solve_gram hreg hb
  have hflux : coordinateFlux X h t x ν = inner ℝ ν z := by
    change (∑ i : Fin 2, ∑ j : Fin 2, ν i * (metricTensor X t x)⁻¹ i j * _) = _
    simp_rw [mul_assoc, ← Finset.mul_sum]
    change (∑ i : Fin 2, ν i * ((metricTensor X t x)⁻¹ *ᵥ (fun j => spatialDerivative h j x)) i) = _
    rw [hz, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hflux]
  dsimp only [ν]
  rw [normal_eq_adjoint, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left]

private theorem gradient_coordinates_on (s : GrowingSurface M) {S : Set Material}
    (hs : UniqueDiffOn ℝ S)
    {χ : Material → M} (hχ : ContinuousOn χ S) {X : ℝ → Material → Ambient}
    {t : ℝ} (ht : 0 ≤ t) {x : Material} (hx : x ∈ S)
    (hparam : EqOn (s.embedding t ∘ χ) (X t) S) (hX : DifferentiableAt ℝ (X t) x)
    (hreg : Function.Injective (fderiv ℝ (X t) x)) (h : ℝ → Ambient → ℝ) (hh : ClassicalSpecies h) :
    ∃ z : Material, fderiv ℝ (X t) x z = surfaceGradient s h t (χ x) ∧
      ∀ i, spatialDerivative (pullback X h t) i x = inner ℝ (fderiv ℝ (X t) x
        (EuclideanSpace.single i 1))
        (fderiv ℝ (X t) x z) := by
  let metricBundle : RiemannianBundle (fun p : M => TangentSpace (𝓡∂ 2) p) :=
    ⟨(s.metric t).toRiemannianMetric⟩
  let E := mvfderiv (𝓡∂ 2) (s.embedding t) (χ x)
  let D := fderiv ℝ (X t) x
  obtain ⟨J, -, hfac⟩ := coordinate_frame s ht hx (hs x hx) (hχ x hx) hX hparam hreg
  let grad := Manifold.riemannianGradient (𝓡∂ 2) (fun q => h t (s.embedding t q)) (χ x)
  have hgrad : D (J.symm grad) = E grad := (hfac _).trans (congrArg E (J.apply_symm_apply grad))
  refine ⟨J.symm grad, hgrad, fun i => ?_⟩
  let w : Material := EuclideanSpace.single i 1
  have hpd := (hh.2 t ht).differentiable (by decide)
  have hpair := Manifold.inner_riemannianGradient (𝓡∂ 2) (fun q => h t (s.embedding t q)) (χ x)
    (J w)
  have hc := species_chain s ht hh (χ x) (J w)
  change fderiv ℝ (h t ∘ X t) x w = inner ℝ (D w) (D (J.symm grad))
  rw [fderiv_comp _ (hpd _) hX, ContinuousLinearMap.comp_apply, ← hparam hx, hgrad, real_inner_comm,
    hfac w]
  exact hc.symm.trans (hpair.symm.trans (s.induced t ht (χ x) grad (J w)))

private theorem general_boundary (s : GrowingSurface M) {a b : Material} (hab : ∀ i, a i < b i)
    {χ : Material → M} (hχ : ContinuousOn χ (rectangle a b)) {X : ℝ → Material → Ambient}
    (hparam : ∀ t, 0 ≤ t → ∀ x ∈ rectangle a b, X t x = s.embedding t (χ x))
    (hX : ContDiffOn ℝ ∞ (fun z : ℝ × Material => X z.1 z.2) (Ici 0 ×ˢ univ))
    (u v : ℝ → Ambient → ℝ) (hu : ClassicalSpecies u) (hv : ClassicalSpecies v)
    {t : ℝ} (ht : 0 ≤ t) {x : Material} (hx : x ∈ rectangle a b)
    (hreg : Function.Injective (fderiv ℝ (X t) x)) {n : TangentSpace (𝓡∂ 2) (χ x)}
    (hn : IsUnitOutwardConormal (s.metric t) (χ x) n)
    (hflux : let N := mvfderiv (𝓡∂ 2) (s.embedding t) (χ x) n
      inner ℝ N (surfaceGradient s u t (χ x)) = 0 ∧ inner ℝ N (surfaceGradient s v t (χ x)) = 0) :
    let p := χ x
    let U := pullback X u
    let V := pullback X v
    let N := mvfderiv (𝓡∂ 2) (s.embedding t) p n
    let ν := coordinateNormal X t x N
    ‖ν‖ = 1 ∧ (∀ y ∈ rectangle a b, inner ℝ ν (y - x) ≤ 0) ∧
      (inner ℝ N (surfaceGradient s u t p) = 0 ↔ coordinateFlux X (U t) t x ν = 0) ∧
      (inner ℝ N (surfaceGradient s v t p) = 0 ↔ coordinateFlux X (V t) t x ν = 0) ∧
      coordinateFlux X (U t) t x ν = 0 ∧ coordinateFlux X (V t) t x ν = 0 := by
  let N := mvfderiv (𝓡∂ 2) (s.embedding t) (χ x) n
  have hpar : EqOn (s.embedding t ∘ χ) (X t) (rectangle a b) := fun y hy => (hparam t ht y hy).symm
  have hd := (slice_smooth hX ht).differentiable (by simp) x
  obtain ⟨hu₁, hout⟩ := normalized_outward_on s (uniqueDiffOn_rectangle hab)
    (convex_rectangle a b) hχ ht hx hpar hd hreg hn
  have hcoord (h : ℝ → Ambient → ℝ) (hh : ClassicalSpecies h) (hphys : inner ℝ N
    (surfaceGradient s h t (χ x)) = 0) :
      coordinateFlux X (pullback X h t) t x (coordinateNormal X t x N) = 0 := by
    obtain ⟨z, hz, hpair⟩ := gradient_coordinates_on s (uniqueDiffOn_rectangle hab) hχ ht hx hpar hd
      hreg h hh
    rw [coordinate_flux_pairing hreg N hpair, hz, hphys, mul_zero]
  have hfu := hcoord u hu hflux.1
  have hfv := hcoord v hv hflux.2
  exact ⟨hu₁, hout, ⟨fun _ => hfu, fun _ => hflux.1⟩, ⟨fun _ => hfv, fun _ => hflux.2⟩, hfu, hfv⟩

/- Area variation and surface divergence -/

private theorem velocity_smooth (s : GrowingSurface M) {t : ℝ} (ht : 0 ≤ t) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, Ambient) ∞ (velocity s t) := by
  intro p
  have h : ContMDiffOn ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Ambient) ∞
      (Function.uncurry fun (p : M) (τ : ℝ) => s.embedding τ p) (univ ×ˢ Ici 0) :=
    s.smooth.comp (contMDiffOn_snd.prodMk contMDiffOn_fst) (fun _ hq => ⟨hq.2, hq.1⟩)
  have hdiff := (h (p, t) ⟨trivial, ht⟩).mfderivWithin (g := fun _ : M => t)
    (m := ∞) contMDiffWithinAt_const (mem_univ p) (fun _ _ => ht) (by simp)
    (uniqueDiffOn_Ici (0 : ℝ)).uniqueMDiffOn
  rw [inTangentCoordinates_model_space (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Ambient)) (fun _ : M => t)
    (s.embedding t) (fun q => mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, Ambient) (fun τ => s.embedding τ q)
      (Ici 0) t) p] at hdiff
  simp only [mfderivWithin_eq_fderivWithin] at hdiff
  exact contMDiffWithinAt_univ.mp (hdiff.clm_apply (contMDiffWithinAt_const (c := (1 : ℝ))))

private theorem divergence_product (s : GrowingSurface M) {t : ℝ} (ht : 0 ≤ t)
    (h : ℝ → Ambient → ℝ) (hh : ClassicalSpecies h) (p : M) :
    surfaceDivergence s t (fun q => h t (s.embedding t q) • velocity s t q) p =
      h t (s.embedding t p) * surfaceDivergence s t (velocity s t) p +
      inner ℝ (velocity s t p) (surfaceGradient s h t p) := by
  let metricBundle : RiemannianBundle (fun p : M => TangentSpace (𝓡∂ 2) p) :=
    ⟨(s.metric t).toRiemannianMetric⟩
  let b := stdOrthonormalBasis ℝ (TangentSpace (𝓡∂ 2) p)
  have he := (embedding_space_smooth s t ht).mdifferentiable (by simp) p
  have hh' := ((hh.2 t ht).differentiable (by decide) (s.embedding t p)).mdifferentiableAt
  have hv := (velocity_smooth s ht).mdifferentiable (by simp) p
  have hcomp (i) := species_chain s ht hh p (b i)
  rw [paired_gradient s ht h hh]
  unfold surfaceDivergence tangentProjection
  have hsm := mvfderiv_fun_smul (hh'.comp p he) hv
  simp only [Function.comp_apply] at hsm
  rw [hsm]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    inner_add_left, real_inner_smul_left, Finset.sum_add_distrib, Finset.mul_sum, map_sum, map_smul,
      smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => (congrArg (fun a => a * _) (hcomp i)).trans (mul_comm _ _)

private theorem mixed_columns (X : ℝ → Material → Ambient)
    (hX : ContDiffOn ℝ ∞ (fun z : ℝ × Material => X z.1 z.2) (Ici 0 ×ˢ univ))
    {t : ℝ} (ht : 0 ≤ t) (x w : Material) :
    DifferentiableAt ℝ (fun y => derivWithin (fun τ => X τ y) (Ici 0) t) x ∧
    HasDerivWithinAt (fun τ => fderiv ℝ (X τ) x w)
      (fderiv ℝ (fun y => derivWithin (fun τ => X τ y) (Ici 0) t) x w) (Ici 0) t := by
  let F := Function.uncurry X
  let S := Ici (0 : ℝ) ×ˢ (univ : Set Material)
  let D := fderivWithin ℝ F S
  let P := (t, x)
  let H := fderivWithin ℝ D S P
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
  have hP : P ∈ S := ⟨ht, trivial⟩
  have dF {τ : ℝ} (hτ : 0 ≤ τ) (y : Material) : HasFDerivWithinAt F (D (τ,y)) S (τ,y) :=
    (hX.differentiableOn (by simp) (τ,y) ⟨hτ, trivial⟩).hasFDerivWithinAt
  have hsp {τ : ℝ} (hτ : 0 ≤ τ) : fderiv ℝ (X τ) x w = D (τ,x) (0,w) := by
    have hh := (dF hτ x).comp (f := fun y => (τ, y)) (s := univ) x
      (hasFDerivAt_prodMk_right τ x).hasFDerivWithinAt (fun _ _ => ⟨hτ, trivial⟩)
    exact congrArg (fun L : Material →L[ℝ] Ambient => L w) (hasFDerivWithinAt_univ.mp hh).fderiv
  have htm (y : Material) : derivWithin (fun τ => X τ y) (Ici 0) t = D (t,y) (1,0) :=
    ((dF ht y).comp_hasDerivWithinAt (f := fun τ => (τ,y)) t
      (HasDerivWithinAt.prodMk (hasDerivWithinAt_id t _) (hasDerivWithinAt_const t _ y))
      (fun _ hτ => ⟨hτ, trivial⟩)).derivWithin (uniqueDiffOn_Ici 0 t ht)
  have dD : HasFDerivWithinAt D H S P :=
    ((hX.fderivWithin hS (m := 1) (by simp)).differentiableOn (by simp) P hP).hasFDerivWithinAt
  have dDw (v : ℝ × Material) : HasFDerivWithinAt (fun q => D q v) (H.flip v) S P := by
    exact ((ContinuousLinearMap.apply ℝ Ambient v).hasFDerivAt.comp_hasFDerivWithinAt P dD)
  have hzt : HasDerivWithinAt (fun τ => D (τ,x) (0,w)) (H (1,0) (0,w)) (Ici 0) t :=
    (dDw (0,w)).comp_hasDerivWithinAt (f := fun τ => (τ,x)) t
      (HasDerivWithinAt.prodMk (hasDerivWithinAt_id t _) (hasDerivWithinAt_const t _ x))
      (fun _ hτ => ⟨hτ, trivial⟩)
  have hzsp := (dDw (1,0)).comp (f := fun y => (t,y)) (s := univ) x
    (hasFDerivAt_prodMk_right t x).hasFDerivWithinAt (fun _ _ => ⟨ht, trivial⟩)
  have heq : fderiv ℝ (fun y => derivWithin (fun τ => X τ y) (Ici 0) t) x w = H (0,w) (1,0) := by
    simp_rw [htm]
    exact congrArg (fun L : Material →L[ℝ] Ambient => L w) (hasFDerivWithinAt_univ.mp hzsp).fderiv
  have hcl : P ∈ closure (interior S) := by simpa [S, interior_prod_eq, closure_prod_eq, P] using ht
  have hsym : H (1,0) (0,w) = H (0,w) (1,0) :=
    (hX P hP).isSymmSndFDerivWithinAt (by simp) hS hcl hP (1,0) (0,w)
  constructor
  · simp_rw [htm]
    exact (hasFDerivWithinAt_univ.mp hzsp).differentiableAt
  rw [heq, ← hsym]
  exact hzt.congr_of_mem (fun τ hτ => hsp hτ) ht

/-- Let `B` be a basis of `T`, let `E` preserve inner products, and let two columns `C τ i` in the
ambient space have value `E (B i)` at `t` and derivative `V (B i)` within `S` at `t`. Then the
logarithm of the area spanned by the columns has, within `S` at `t`, the derivative given by the
trace `∑ ⟪V eᵢ, E eᵢ⟫` over the standard orthonormal basis of `T`. -/
private theorem log_area_rate {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [FiniteDimensional ℝ T] (B : Module.Basis (Fin 2) ℝ T) (E V : T →L[ℝ] Ambient)
    (his : ∀ u v, inner ℝ (E u) (E v) = inner ℝ u v) {C : ℝ → Fin 2 → Ambient} {S : Set ℝ} {t : ℝ}
    (hC : ∀ i, C t i = E (B i)) (hC' : ∀ i, HasDerivWithinAt (fun τ => C τ i) (V (B i)) S t) :
    HasDerivWithinAt (fun τ => Real.log (Real.sqrt |(Matrix.gram ℝ (C τ)).det|))
      (∑ i, inner ℝ (V (stdOrthonormalBasis ℝ T i)) (E (stdOrthonormalBasis ℝ T i))) S t := by
  let K := E.adjoint ∘L V
  let Z := LinearMap.toMatrix B B K.toLinearMap
  have hG : Matrix.gram ℝ (C t) = Matrix.gram ℝ B := by
    ext i j
    simp only [Matrix.gram_apply, hC, his]
  have hdet : (Matrix.gram ℝ (C t)).det ≠ 0 :=
    hG ▸ Matrix.det_gram_ne_zero_iff_linearIndependent.mpr B.linearIndependent
  have hV (i j) : inner ℝ (E (B i)) (V (B j)) = ∑ k, inner ℝ (B i) (B k) * Z k j := by
    rw [← E.adjoint_inner_right]
    change inner ℝ (B i) (K (B j)) = _
    conv_lhs => rw [← B.sum_repr (K (B j)), inner_sum]
    simp only [real_inner_smul_right, mul_comm, Z, LinearMap.toMatrix_apply,
      ContinuousLinearMap.coe_coe]
  have htrace : ∑ i, inner ℝ (V (stdOrthonormalBasis ℝ T i)) (E (stdOrthonormalBasis ℝ T i)) =
      Z.trace := by
    rw [← LinearMap.trace_eq_matrix_trace, LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ T)]
    exact Finset.sum_congr rfl fun i _ =>
      ((E.adjoint_inner_right _ _).trans (real_inner_comm _ _)).symm
  have h (i j) := (hC' i).inner ℝ (hC' j)
  have hd : HasDerivWithinAt (fun τ => (Matrix.gram ℝ (C τ)).det)
      (2 * (Matrix.gram ℝ (C t)).det * Z.trace) S t := by
    simp only [Matrix.det_fin_two, Matrix.gram_apply]
    refine (((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))).congr_deriv ?_
    simp only [hC, his, real_inner_comm (E _) (V _), hV, Fin.sum_univ_two, Matrix.trace_fin_two,
      real_inner_comm (B 0) (B 1)]
    ring
  rw [htrace]
  have hl := ((hd.log hdet).div_const 2).congr_deriv
    (show _ = Z.trace by field_simp)
  simpa only [Real.log_sqrt (abs_nonneg _), Real.log_abs] using hl

private theorem divergence_eq_dilution_on (s : GrowingSurface M) {S₀ : Set Material}
    (hS₀ : UniqueDiffOn ℝ S₀)
    {χ : Material → M} (hχ : ContinuousOn χ S₀) {X : ℝ → Material → Ambient}
    (hparam : ∀ t, 0 ≤ t → ∀ x ∈ S₀, X t x = s.embedding t (χ x))
    (hX : ContDiffOn ℝ ∞ (fun z : ℝ × Material => X z.1 z.2) (Ici 0 ×ˢ univ))
    {t : ℝ} (ht : 0 ≤ t) {x : Material} (hx : x ∈ S₀)
    (hreg : Function.Injective (fderiv ℝ (X t) x)) :
    surfaceDivergence s t (velocity s t) (χ x) = dilution X t x := by
  let metricBundle : RiemannianBundle (fun p : M => TangentSpace (𝓡∂ 2) p) :=
    ⟨(s.metric t).toRiemannianMetric⟩
  let V := mvfderiv (𝓡∂ 2) (velocity s t) (χ x)
  let Y := fun y => derivWithin (fun τ => X τ y) (Ici 0) t
  have hpar : EqOn (s.embedding t ∘ χ) (X t) S₀ := fun y hy => (hparam t ht y hy).symm
  have hd := (slice_smooth hX ht).differentiable (by simp) x
  obtain ⟨J, hJ, hfac⟩ := coordinate_frame s ht hx (hS₀ x hx) (hχ x hx) hd hpar hreg
  let B := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map J.toLinearEquiv
  have hB (i) : B i = J (EuclideanSpace.single i 1) := by simp [B]
  have hY' : EqOn (velocity s t ∘ χ) Y S₀ := fun y hy => velocity_eq s (fun τ hτ =>
    hparam τ hτ y hy) ht
  have hDY (w) : fderiv ℝ Y x w = V (J w) := by
    rw [← (mixed_columns X hX ht x 0).1.fderivWithin (hS₀ x hx),
      ← fderivWithin_congr hY' (hY' hx), hJ]
    exact fderivWithin_comp_coord ((velocity_smooth s ht).mdifferentiable (by simp) _)
      (coord_mdifferentiable s ht hx (hχ x hx) hd.differentiableWithinAt hpar) (hS₀ x hx) w
  exact ((log_area_rate B (mvfderiv (𝓡∂ 2) (s.embedding t) (χ x)) V
    (fun u v => (s.induced t ht _ u v).symm)
    (C := fun τ i => fderiv ℝ (X τ) x (EuclideanSpace.single i 1)) (fun i => by rw [hB, ← hfac])
    fun i => by rw [hB, ← hDY]; exact (mixed_columns X hX ht x _).2).derivWithin
      (uniqueDiffOn_Ici 0 t ht)).symm

private theorem evolution_from_laplacian (s : GrowingSurface M) {X : ℝ → Material → Ambient}
    {p : M} {x : Material} (hparam : ∀ τ, 0 ≤ τ → X τ x = s.embedding τ p)
    {t : ℝ} (ht : 0 ≤ t) (h : ℝ → Ambient → ℝ) (hh : ClassicalSpecies h) (δ r : ℝ)
    (hm : eulerianDerivative s h t p + surfaceDivergence s t
      (fun q => h t (s.embedding t q) • velocity s t q) p = δ * surfaceLaplacian s h t p + r)
    (hd : surfaceDivergence s t (velocity s t) p = dilution X t x)
    (hlap : surfaceLaplacian s h t p = coordinateDiffusion X (pullback X h t) t x) :
    derivWithin (fun τ => pullback X h τ x) (Ici 0) t =
      δ * coordinateDiffusion X (pullback X h t) t x - dilution X t x * pullback X h t x + r := by
  rw [divergence_product s ht h hh, hd, hlap] at hm
  rw [material_derivative s hparam h hh ht, pullback, hparam t ht]
  linarith

/- The induced connection in a preferred frame -/

/-- At a point `y` of the target of the preferred chart at `p`, the preferred extension of a
tangent vector `v` at `p` is the image of `v` under the derivative of the inverse chart at `y`
within the range of the model. -/
private theorem frame_in_chart {p : M} (v : TangentSpace (𝓡∂ 2) p) {y : Material}
    (hy : y ∈ (extChartAt (𝓡∂ 2) p).target) :
    FiberBundle.extend Material v ((extChartAt (𝓡∂ 2) p).symm y) =
      mfderivWithin 𝓘(ℝ, Material) (𝓡∂ 2) (extChartAt (𝓡∂ 2) p).symm (range (𝓡∂ 2))
        y (v : Material) := by
  let c := trivializationAt Material (TangentSpace (𝓡∂ 2) (M := M)) p
  let q := (extChartAt (𝓡∂ 2) p).symm y
  have hq : q ∈ (chartAt (EuclideanHalfSpace 2) p).source := by
    simpa only [extChartAt_source] using (extChartAt (𝓡∂ 2) p).map_target hy
  have hp : p ∈ c.baseSet := FiberBundle.mem_baseSet_trivializationAt' p
  have hcoord : (c ⟨p,v⟩).2 = v := by
    rw [← Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) c hp,
      show c.continuousLinearMapAt ℝ p = ContinuousLinearMap.id ℝ _ by
        rw [TangentBundle.continuousLinearMapAt_trivializationAt (mem_chart_source _ p),
          mfderiv_extChartAt_self]]
    rfl
  have h := (Trivialization.symmL_apply (R := ℝ) c hq v).symm
  rw [TangentBundle.symmL_trivializationAt hq, (extChartAt (𝓡∂ 2) p).right_inv hy] at h
  change c.symm q (c ⟨p,v⟩).2 = _
  rw [hcoord]
  exact h

private theorem chart_frame_constant {p : M} (v : TangentSpace (𝓡∂ 2) p) :
    let c := extChartAt (𝓡∂ 2) p
    (fun y => (mpullbackWithin 𝓘(ℝ, Material) (𝓡∂ 2) c.symm (FiberBundle.extend Material v)
      (range (𝓡∂ 2)) y : Material)) =ᶠ[𝓝[range (𝓡∂ 2)] (c p)] fun _ => (v : Material) := by
  let c := extChartAt (𝓡∂ 2) p
  filter_upwards [extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 2) p] with y hy
  change (mfderivWithin 𝓘(ℝ, Material) (𝓡∂ 2) c.symm (range (𝓡∂ 2)) y).inverse
    (FiberBundle.extend Material v (c.symm y)) = v
  rw [frame_in_chart v hy]
  exact (isInvertible_mfderivWithin_extChartAt_symm hy).inverse_apply_self _

private theorem bracket_frame_zero {p : M} (v w : TangentSpace (𝓡∂ 2) p) :
    mlieBracket (𝓡∂ 2) (FiberBundle.extend Material v) (FiberBundle.extend Material w) p = 0 := by
  rw [← mlieBracketWithin_univ, mlieBracketWithin_apply]
  simp only [preimage_univ, univ_inter]
  rw [Filter.EventuallyEq.lieBracketWithin_vectorField_eq_of_mem
    (chart_frame_constant v) (chart_frame_constant w) (mem_range_self _)]
  have hu : UniqueDiffWithinAt ℝ (range (𝓡∂ 2)) (extChartAt (𝓡∂ 2) p p) :=
    (𝓡∂ 2).uniqueDiffWithinAt_image
  have hconst (z : Material) : fderivWithin ℝ (fun _ : Material => z) (range (𝓡∂ 2))
      (extChartAt (𝓡∂ 2) p p) = 0 := (hasFDerivWithinAt_const _ _ _).fderivWithin hu
  have hz : lieBracketWithin ℝ (fun _ : Material => (v : Material)) (fun _ => (w : Material))
      (range (𝓡∂ 2)) (extChartAt (𝓡∂ 2) p p) = 0 := by
    unfold lieBracketWithin
    rw [hconst w, hconst v]
    exact sub_self _
  exact (congrArg (fun z : Material => (mfderiv (𝓡∂ 2) 𝓘(ℝ, Material)
    (extChartAt (𝓡∂ 2) p) p).inverse z) hz).trans (map_zero _)

private def pushFrame (F : M → Ambient) {p : M} (v : TangentSpace (𝓡∂ 2) p) (q : M) : Ambient :=
  mvfderiv (𝓡∂ 2) F q (FiberBundle.extend Material v q)

private theorem pushFrame_smooth {F : M → Ambient} (hF : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Ambient) ∞ F)
    {p : M} (v : TangentSpace (𝓡∂ 2) p) : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, Ambient) ∞ (pushFrame F v) p :=
  (hF p).mvfderiv (FiberBundle.contMDiffAt_extend (𝓡∂ 2) Material v) (by simp)

private theorem pushFrame_coordinate {F : M → Ambient} (hF : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Ambient) ∞ F)
    {p : M} (v : TangentSpace (𝓡∂ 2) p) :
    let c := extChartAt (𝓡∂ 2) p
    pushFrame F v ∘ c.symm =ᶠ[𝓝[range (𝓡∂ 2)] (c p)] fun y =>
      fderivWithin ℝ (F ∘ c.symm) (range (𝓡∂ 2)) y (v : Material) := by
  let c := extChartAt (𝓡∂ 2) p
  filter_upwards [extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 2) p] with y hy
  have h := fderivWithin_comp_coord (hF.mdifferentiable (by simp) (c.symm y))
    (mdifferentiableWithinAt_extChartAt_symm (I := 𝓡∂ 2) hy)
    ((𝓡∂ 2).uniqueDiffOn y (extChartAt_target_subset_range p hy)) v
  change mvfderiv (𝓡∂ 2) F (c.symm y) (FiberBundle.extend Material v (c.symm y)) = _
  rw [frame_in_chart v hy]
  exact h.symm

private theorem pushFrame_symm {F : M → Ambient} (hF : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Ambient) ∞ F)
    {p : M} (u v : TangentSpace (𝓡∂ 2) p) :
    mvfderiv (𝓡∂ 2) (pushFrame F v) p u = mvfderiv (𝓡∂ 2) (pushFrame F u) p v := by
  let c := extChartAt (𝓡∂ 2) p
  let S := range (𝓡∂ 2)
  let f := F ∘ c.symm
  let D := fderivWithin ℝ f S
  let H := fderivWithin ℝ D S (c p)
  have hp : c p ∈ S := mem_range_self _
  have hcs : ContDiffWithinAt ℝ ∞ f S (c p) :=
    ((hF (c.symm (c p))).comp_contMDiffWithinAt _ (contMDiffWithinAt_extChartAt_symm_range_self
      p)).contDiffWithinAt
  have hD : HasFDerivWithinAt D H S (c p) :=
    ((hcs.fderivWithin_right (m := 1) (𝓡∂ 2).uniqueDiffOn (by simp) hp).differentiableWithinAt
      (by simp)).hasFDerivWithinAt
  have hsecond (u v : TangentSpace (𝓡∂ 2) p) : mvfderiv (𝓡∂ 2) (pushFrame F v) p u = H u v := by
    rw [((pushFrame_smooth hF v).mdifferentiableAt (by simp)).mvfderiv]
    change fderivWithin ℝ (pushFrame F v ∘ c.symm) S (c p) u = H u v
    have heq := pushFrame_coordinate hF v
    rw [heq.fderivWithin_eq_of_mem hp]
    have hfe : HasFDerivWithinAt (fun y => D y v) (H.flip v) S (c p) :=
      (ContinuousLinearMap.apply ℝ (E' := Material) Ambient v).hasFDerivAt.comp_hasFDerivWithinAt _
        hD
    exact congrArg (fun L : Material →L[ℝ] Ambient => L u) (hfe.fderivWithin
      ((𝓡∂ 2).uniqueDiffOn _ hp))
  rw [hsecond, hsecond]
  exact hcs.isSymmSndFDerivWithinAt (by simp) (𝓡∂ 2).uniqueDiffOn
    ((𝓡∂ 2).range_subset_closure_interior hp) hp u v

omit [IsManifold (𝓡∂ 2) ∞ M] in
private theorem inner_derivative {a b : M → Ambient} {p : M}
    (ha : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Ambient) a p)
    (hb : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Ambient) b p) (u : TangentSpace (𝓡∂ 2) p) :
    mvfderiv (𝓡∂ 2) (fun q => inner ℝ (a q) (b q)) p u =
      inner ℝ (a p) (mvfderiv (𝓡∂ 2) b p u) + inner ℝ (mvfderiv (𝓡∂ 2) a p u) (b p) := by
  let c := extChartAt (𝓡∂ 2) p
  let S := range (𝓡∂ 2)
  have ha' : DifferentiableWithinAt ℝ (a ∘ c.symm) S (c p) :=
    ha.differentiableWithinAt_writtenInExtChartAt
  have hb' : DifferentiableWithinAt ℝ (b ∘ c.symm) S (c p) :=
    hb.differentiableWithinAt_writtenInExtChartAt
  have hab : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) (fun q => inner ℝ (a q) (b q)) p := by
    apply (mdifferentiableAt_iff ..).mpr
    exact ⟨ha.continuousAt.inner hb.continuousAt, ha'.inner ℝ hb'⟩
  rw [hab.mvfderiv, ha.mvfderiv, hb.mvfderiv]
  have hh := (ha'.hasFDerivWithinAt.inner ℝ hb'.hasFDerivWithinAt).fderivWithin
    ((𝓡∂ 2).uniqueDiffWithinAt_image (x := (chartAt (EuclideanHalfSpace 2) p) p))
  have e := congrArg (fun L : Material →L[ℝ] ℝ => L u) hh
  change _ = inner ℝ ((a ∘ c.symm) (c p)) (fderivWithin ℝ (b ∘ c.symm) S (c p) u) +
    inner ℝ (fderivWithin ℝ (a ∘ c.symm) S (c p) u) ((b ∘ c.symm) (c p)) at e
  simp only [Function.comp_apply, c, extChartAt_to_inv] at e
  exact e

private theorem gauss_frame [RiemannianBundle (fun q : M => TangentSpace (𝓡∂ 2) q)]
    [IsContMDiffRiemannianBundle (𝓡∂ 2) 1 (EuclideanSpace ℝ (Fin 2)) (fun q : M => TangentSpace
      (𝓡∂ 2) q)]
    {F : M → Ambient} (hF : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Ambient) ∞ F)
    (hIso : ∀ (q : M) (u v : TangentSpace (𝓡∂ 2) q), inner ℝ u v =
      inner ℝ (mvfderiv (𝓡∂ 2) F q u) (mvfderiv (𝓡∂ 2) F q v)) {p : M}
    (u v w : TangentSpace (𝓡∂ 2) p) :
    inner ℝ (CovariantDerivative.leviCivitaConnection (𝓡∂ 2) M (FiberBundle.extend Material v) p u)
      w =
      inner ℝ (mvfderiv (𝓡∂ 2) (pushFrame F v) p u) (mvfderiv (𝓡∂ 2) F p w) := by
  let Y := fun (z : TangentSpace (𝓡∂ 2) p) => FiberBundle.extend Material z
  let V := fun z => pushFrame F (p := p) z
  let D := mvfderiv (𝓡∂ 2) F p
  let H := fun u v => mvfderiv (𝓡∂ 2) (V v) p u
  have Hd (u v w : TangentSpace (𝓡∂ 2) p) : mvfderiv (𝓡∂ 2) (fun q => inner ℝ (Y v q) (Y w q)) p u =
      inner ℝ (D v) (H u w) + inner ℝ (H u v) (D w) := by
    have eqf : (fun q => inner ℝ (Y v q) (Y w q)) = fun q => inner ℝ (V v q) (V w q) :=
      funext fun q => hIso q _ _
    rw [eqf, inner_derivative ((pushFrame_smooth hF v).mdifferentiableAt (by simp))
      ((pushFrame_smooth hF w).mdifferentiableAt (by simp))]
    simp [V, pushFrame, H, D]
  have hk := CovariantDerivative.leviCivitaConnection_apply_inner (𝓡∂ 2)
    (FiberBundle.mdifferentiableAt_extend _ Material u) (FiberBundle.mdifferentiableAt_extend _
      Material v)
    (FiberBundle.mdifferentiableAt_extend _ Material w)
  simp only [FiberBundle.extend_apply_self, bracket_frame_zero, inner_zero_right, sub_zero,
    add_zero] at hk
  rw [hk]
  change (_ + _ - _) / 2 = inner ℝ (H u v) (D w)
  rw [Hd u v w, Hd v w u, Hd w u v]
  have HS (a b) : H a b = H b a := pushFrame_symm hF a b
  rw [HS v u, HS w v, HS w u, real_inner_comm (D v), real_inner_comm (D w), real_inner_comm (D u)]
  ring

private theorem hessian_lift [RiemannianBundle (fun q : M => TangentSpace (𝓡∂ 2) q)]
    [IsContMDiffRiemannianBundle (𝓡∂ 2) 1 (EuclideanSpace ℝ (Fin 2)) (fun q : M => TangentSpace
      (𝓡∂ 2) q)]
    [IsContMDiffRiemannianBundle (𝓡∂ 2) ∞ (EuclideanSpace ℝ (Fin 2)) (fun q : M => TangentSpace
      (𝓡∂ 2) q)]
    {F : M → Ambient} (hF : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Ambient) ∞ F)
    (hIso : ∀ (q : M) (u v : TangentSpace (𝓡∂ 2) q), inner ℝ u v =
      inner ℝ (mvfderiv (𝓡∂ 2) F q u) (mvfderiv (𝓡∂ 2) F q v))
    {f : M → ℝ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 2 f) {S : Set Material} {x : Material}
    {χ : Material → M} (hχ : MDifferentiableWithinAt 𝓘(ℝ, Material) (𝓡∂ 2) χ S x)
    (hx : x ∈ S) (hS : UniqueDiffWithinAt ℝ S x) {W : Material → Ambient}
    (hW : DifferentiableAt ℝ W x) (heq : W =ᶠ[𝓝[S] x] fun y => mvfderiv (𝓡∂ 2) F (χ y)
      (Manifold.riemannianGradient (𝓡∂ 2) f (χ y)))
    (u : Material) (v : TangentSpace (𝓡∂ 2) (χ x)) :
    Manifold.hessian (𝓡∂ 2) f (χ x) (mfderivWithin 𝓘(ℝ, Material) (𝓡∂ 2) χ S x u) v =
      inner ℝ (fderiv ℝ W x u) (mvfderiv (𝓡∂ 2) F (χ x) v) := by
  let p := χ x
  let J := mfderivWithin 𝓘(ℝ, Material) (𝓡∂ 2) χ S x
  let D := mvfderiv (𝓡∂ 2) F p
  let G := Manifold.riemannianGradient (𝓡∂ 2) f p
  let α := fun q => mvfderiv (𝓡∂ 2) f q (FiberBundle.extend Material v q)
  let P := pushFrame F v
  have hα : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) α p :=
    ((hf p).mvfderiv (FiberBundle.contMDiffAt_extend (𝓡∂ 2) Material v) (m :=
      1) (by decide)).mdifferentiableAt one_ne_zero
  have hP := (pushFrame_smooth hF v).mdifferentiableAt (by simp)
  have hcomp := fderivWithin_comp_coord hP hχ hS u
  have hscalar := fderivWithin_comp_coord hα hχ hS u
  have hpair : (α ∘ χ) =ᶠ[𝓝[S] x] fun y => inner ℝ (W y) (P (χ y)) := by
    filter_upwards [heq] with y hy
    exact (Manifold.inner_riemannianGradient (𝓡∂ 2) f (χ y) _).symm.trans
      ((hIso _ _ _).trans (congrArg (fun z => inner ℝ z (P (χ y))) hy.symm))
  have hPc : DifferentiableWithinAt ℝ (P ∘ χ) S x :=
    (hP.comp_mdifferentiableWithinAt x hχ).differentiableWithinAt
  have hd := (hW.hasFDerivAt.hasFDerivWithinAt.inner ℝ hPc.hasFDerivWithinAt).fderivWithin hS
  have hxW : W x = D G := heq.self_of_nhdsWithin hx
  have hpv : P p = D v := by simp [P, D, pushFrame, p]
  have hfirst : mvfderiv (𝓡∂ 2) α p (J u) =
      inner ℝ (D G) (mvfderiv (𝓡∂ 2) P p (J u)) + inner ℝ (fderiv ℝ W x u) (D v) := by
    rw [← hpv, ← hxW]
    refine hscalar.symm.trans ?_
    rw [hpair.fderivWithin_eq_of_mem hx]
    refine .trans ?_ (congrArg (fun z => inner ℝ (W x) z + _) hcomp)
    exact congrArg (fun L : Material →L[ℝ] ℝ => L u) hd
  let Γ := CovariantDerivative.leviCivitaConnection (𝓡∂ 2) M (FiberBundle.extend Material v) p (J u)
  have hΓ : mvfderiv (𝓡∂ 2) f p Γ = inner ℝ (D G) (mvfderiv (𝓡∂ 2) P p (J u)) := by
    rw [← Manifold.inner_riemannianGradient, real_inner_comm]
    exact (gauss_frame hF hIso (J u) v G).trans (real_inner_comm _ _)
  change mvfderiv (𝓡∂ 2) α p (J u) - mvfderiv (𝓡∂ 2) f p Γ = _
  rw [hfirst, hΓ, add_sub_cancel_left]

/- The Laplace–Beltrami operator at a regular material point -/

private def planeGrad (X : ℝ → Material → Ambient) (h : Material →
    ℝ) (t : ℝ) (y : Material) : Material :=
  WithLp.toLp 2 ((metricTensor X t y)⁻¹ *ᵥ (fun j => spatialDerivative h j y))

private theorem gram_differentiable {X : ℝ → Material → Ambient} {t : ℝ}
    (hX : ContDiff ℝ ∞ (X t)) (y : Material) (i j : Fin 2) :
    DifferentiableAt ℝ (fun z => metricTensor X t z i j) y := by
  have hd := (hX.fderiv_right (m := 1) (by simp)).differentiable (by simp) y
  exact (hd.clm_apply (differentiableAt_const _)).inner ℝ (hd.clm_apply (differentiableAt_const _))

private theorem gram_det_differentiable {X : ℝ → Material → Ambient} {t : ℝ}
    (hX : ContDiff ℝ ∞ (X t)) (x : Material) : DifferentiableAt ℝ (fun y =>
      (metricTensor X t y).det) x := by
  have hd := gram_differentiable hX x
  simp only [Matrix.det_fin_two]
  exact ((hd 0 0).mul (hd 1 1)).sub ((hd 0 1).mul (hd 1 0))

private theorem area_differentiable {X : ℝ → Material → Ambient} {t : ℝ} {x : Material}
    (hX : ContDiff ℝ ∞ (X t)) (hx : (metricTensor X t x).det ≠ 0) :
    DifferentiableAt ℝ (areaDensity X t) x := by
  have hd := gram_det_differentiable hX x
  exact (hd.abs hx).sqrt (abs_ne_zero.mpr hx)

private theorem inverse_differentiable {X : ℝ → Material → Ambient} {t : ℝ} {x : Material}
    (hX : ContDiff ℝ ∞ (X t)) (hx : (metricTensor X t x).det ≠ 0) (i j : Fin 2) :
    DifferentiableAt ℝ (fun y => (metricTensor X t y)⁻¹ i j) x := by
  have hG := gram_differentiable hX x
  simp_rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  refine ((gram_det_differentiable hX x).inv hx).mul ?_
  simp_rw [Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j <;> first | exact hG _ _ | exact (hG _ _).neg

/-- The coordinate derivatives of a `C²` function on the material plane are differentiable. -/
private theorem spatial_differentiable {h : Material → ℝ} (hh : ContDiff ℝ 2 h) (i : Fin 2)
    (x : Material) : DifferentiableAt ℝ (spatialDerivative h i) x :=
  ((hh.fderiv_right (m := 1) (by decide)).differentiable (by decide) x).clm_apply
    (differentiableAt_const _)

private theorem grad_differentiable {X : ℝ → Material → Ambient} {h : Material →
    ℝ} {t : ℝ} {x : Material}
    (hX : ContDiff ℝ ∞ (X t)) (hh : ContDiff ℝ 2 h) (hx : (metricTensor X t x).det ≠ 0) :
    DifferentiableAt ℝ (planeGrad X h t) x := by
  apply (differentiableAt_piLp 2).mpr
  intro i
  change DifferentiableAt ℝ (fun y => ∑ j : Fin 2, (metricTensor X t y)⁻¹ i j * spatialDerivative h
    j y) x
  exact DifferentiableAt.fun_sum fun j _ => (inverse_differentiable hX hx i j).mul
    (spatial_differentiable hh j x)

private theorem diffusion_split {X : ℝ → Material → Ambient} {h : Material →
    ℝ} {t : ℝ} {x : Material}
    (hX : ContDiff ℝ ∞ (X t)) (hh : ContDiff ℝ 2 h) (hx : (metricTensor X t x).det ≠ 0) :
    let Z := planeGrad X h t
    let A := areaDensity X t
    coordinateDiffusion X h t x = fderiv ℝ A x (Z x) / A x + LinearMap.trace ℝ Material
      (fderiv ℝ Z x).toLinearMap := by
  let Z := planeGrad X h t
  let A := areaDensity X t
  let e := fun i : Fin 2 => EuclideanSpace.single i (1 : ℝ)
  let term := fun i j y => A y * (metricTensor X t y)⁻¹ i j * spatialDerivative h j y
  have hA := area_differentiable hX hx
  have hZ := grad_differentiable hX hh hx
  have ht' (i j) : DifferentiableAt ℝ (term i j) x :=
    (hA.mul (inverse_differentiable hX hx i j)).mul (spatial_differentiable hh j x)
  have hsum (i) : (fun y => A y * Z y i) = fun y => ∑ j, term i j y := by
    funext y
    change A y * (∑ j, (metricTensor X t y)⁻¹ i j * spatialDerivative h j y) = _
    simp only [Finset.mul_sum, term, mul_assoc]
  have hrow (i) : ∑ j, fderiv ℝ (term i j) x (e i) =
      A x * (fderiv ℝ Z x (e i)) i + Z x i * fderiv ℝ A x (e i) := by
    have hp := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (Z x) i).comp x hZ.hasFDerivAt
    have hprod := (hA.hasFDerivAt.fun_mul hp).fderiv
    change fderiv ℝ (fun y => A y * Z y i) x = _ at hprod
    rw [hsum i, fderiv_fun_sum (fun j _ => ht' i j)] at hprod
    have HP := congrArg (fun L : Material →L[ℝ] ℝ => L (e i)) hprod
    simp only [sum_apply, add_apply, smul_apply, smul_eq_mul] at HP
    exact HP
  have htrace : LinearMap.trace ℝ Material (fderiv ℝ Z x).toLinearMap = ∑ i,
    (fderiv ℝ Z x (e i)) i := by
    rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis]
    simp [Matrix.trace, LinearMap.toMatrix_apply, e]
  have hz : ∑ i, Z x i * fderiv ℝ A x (e i) = fderiv ℝ A x (Z x) := by
    conv_rhs => rw [← expand_material (Z x), map_sum]
    simp only [map_smul, smul_eq_mul, e]
  have ha : A x ≠ 0 := (Real.sqrt_pos.mpr (abs_pos.mpr hx)).ne'
  change 1 / A x * (∑ i, ∑ j, fderiv ℝ (term i j) x (e i)) =
    fderiv ℝ A x (Z x) / A x + LinearMap.trace ℝ Material (fderiv ℝ Z x).toLinearMap
  simp_rw [hrow]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hz, htrace]
  field_simp [ha]
  ring

private theorem area_rate {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [FiniteDimensional ℝ T]
    {X : ℝ → Material → Ambient} {t : ℝ} {x : Material} (hX : ContDiff ℝ ∞ (X t))
    (hx : (metricTensor X t x).det ≠ 0) (z : Material) (J : Material ≃L[ℝ] T) (E : T →L[ℝ] Ambient)
    (hfac : ∀ u, fderiv ℝ (X t) x u = E (J u)) (his : ∀ u v, inner ℝ (E u) (E v) = inner ℝ u v) :
    let V := (fderiv ℝ (fderiv ℝ (X t)) x z).comp J.symm.toContinuousLinearMap
    fderiv ℝ (areaDensity X t) x z / areaDensity X t x =
      ∑ i, inner ℝ (V (stdOrthonormalBasis ℝ T i)) (E (stdOrthonormalBasis ℝ T i)) := by
  let line := fun τ : ℝ => x + τ • z
  have hline : HasDerivAt line z 0 := by
    simpa only [one_smul, id_eq] using (((hasDerivAt_id (0 : ℝ)).smul_const z).const_add x)
  have hline0 : line 0 = x := by simp [line]
  let e := fun i : Fin 2 => EuclideanSpace.single i (1 : ℝ)
  let V := (fderiv ℝ (fderiv ℝ (X t)) x z).comp J.symm.toContinuousLinearMap
  let B := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map J.toLinearEquiv
  have hB (i) : B i = J (e i) := by simp [B, e]
  have hD := (hX.fderiv_right (m := 1) (by simp)).differentiable (by decide) x
  have hcol (i) : HasDerivWithinAt (fun τ => fderiv ℝ (X t) (line τ) (e i)) (V (B i)) univ 0 := by
    have h := ((ContinuousLinearMap.apply ℝ Ambient (e i)).hasFDerivAt.comp x
      hD.hasFDerivAt).comp_hasDerivAt_of_eq 0 hline hline0.symm
    simp only [hB, V, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      J.symm_apply_apply]
    exact h.hasDerivWithinAt
  have hlog := log_area_rate B E V his (C := fun τ i => fderiv ℝ (X t) (line τ) (e i))
    (fun i => by rw [hline0, hB, hfac]) hcol
  have ha₀ : areaDensity X t x ≠ 0 := (Real.sqrt_pos.mpr (abs_pos.mpr hx)).ne'
  have h := ((area_differentiable hX hx).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline hline0.symm).log
    (by simpa only [Function.comp_apply, hline0] using ha₀)
  simpa only [Function.comp_apply, hline0] using! h.unique (hasDerivWithinAt_univ.mp hlog)

private theorem plane_trace {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [FiniteDimensional ℝ T]
    (J : Material ≃L[ℝ] T) (L : Material →L[ℝ] Material) :
    (∑ i, inner ℝ (J (L (J.symm (stdOrthonormalBasis ℝ T i)))) (stdOrthonormalBasis ℝ T i)) =
      LinearMap.trace ℝ Material L.toLinearMap := by
  rw [← LinearMap.trace_conj' L.toLinearMap J.toLinearEquiv,
    LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ T)]
  exact Finset.sum_congr rfl fun i _ => real_inner_comm _ _

private theorem regular_of_det {X : ℝ → Material → Ambient} {t : ℝ} {x : Material}
    (h : (metricTensor X t x).det ≠ 0) : Function.Injective (fderiv ℝ (X t) x) := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  apply LinearMap.injective_of_linearIndependent (f := (fderiv ℝ (X t) x).toLinearMap) b.span_eq
  apply Matrix.linearIndependent_of_det_gram_ne_zero
  convert h using 2
  ext i j
  simp [b, metricTensor]

private theorem coordinate_laplacian_on (s : GrowingSurface M) {S : Set Material}
    (hS : UniqueDiffOn ℝ S)
    {χ : Material → M} (hχ : ContinuousOn χ S) {X : ℝ → Material → Ambient}
    {t : ℝ} (ht : 0 ≤ t) (hX : ContDiff ℝ ∞ (X t)) (hpar : EqOn (s.embedding t ∘ χ) (X t) S)
    {x : Material} (hx : x ∈ S) (hreg : Function.Injective (fderiv ℝ (X t) x))
    (h : ℝ → Ambient → ℝ) (hh : ClassicalSpecies h) :
    surfaceLaplacian s h t (χ x) = coordinateDiffusion X (pullback X h t) t x := by
  let metricBundle : RiemannianBundle (fun p : M => TangentSpace (𝓡∂ 2) p) :=
    ⟨(s.metric t).toRiemannianMetric⟩
  let p := χ x
  let E := mvfderiv (𝓡∂ 2) (s.embedding t) p
  let F := fderiv ℝ (X t)
  let U := pullback X h t
  let Z := planeGrad X U t
  let W := fun y => F y (Z y)
  let b := stdOrthonormalBasis ℝ (TangentSpace (𝓡∂ 2) p)
  have hd := hX.differentiable (by simp)
  obtain ⟨J, hJ, hfac⟩ := coordinate_frame s ht hx (hS x hx) (hχ x hx) (hd x) hpar hreg
  have hE (u v : TangentSpace (𝓡∂ 2) p) : inner ℝ (E u) (E v) = inner ℝ u v :=
    (s.induced t ht p u v).symm
  have hdet := det_metric_ne hreg
  have hU : ContDiff ℝ 2 U := (hh.2 t ht).comp (hX.of_le (by simp))
  have hZ : DifferentiableAt ℝ Z x := grad_differentiable hX hU hdet
  have hF : DifferentiableAt ℝ F x := (hX.fderiv_right (m := 1) (by simp)).differentiable
    (by decide) x
  have heq : W =ᶠ[𝓝[S] x] fun y => surfaceGradient s h t (χ y) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((gram_det_differentiable hX
      x).continuousAt.eventually_ne hdet)] with y hy hyr
    obtain ⟨z, hgrad, hpair⟩ := gradient_coordinates_on s hS hχ ht hy hpar (hd y)
      (regular_of_det hyr) h hh
    have hz := solve_gram (regular_of_det hyr) hpair
    exact (congrArg (F y) (congrArg (WithLp.toLp 2) hz)).trans hgrad
  have hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 2 (h t ∘ s.embedding t) :=
    (hh.2 t ht).contMDiff.comp ((embedding_space_smooth s t ht).of_le (by simp))
  have hχ' := coord_mdifferentiable s ht hx (hχ x hx) (hd x).differentiableWithinAt hpar
  have hess (i) : Manifold.hessian (𝓡∂ 2) (h t ∘ s.embedding t) p (b i) (b i) =
      inner ℝ (fderiv ℝ W x (J.symm (b i))) (E (b i)) := by
    have heq' := hessian_lift (embedding_space_smooth s t ht) (s.induced t ht) hf hχ' hx (hS x hx)
      (hF.clm_apply hZ) heq (J.symm (b i)) (b i)
    rwa [show mfderivWithin 𝓘(ℝ, Material) (𝓡∂ 2) χ S x (J.symm (b i)) = b i from
      (hJ _).symm.trans (J.apply_symm_apply _)] at heq'
  have hDW (u : Material) : fderiv ℝ W x u = F x (fderiv ℝ Z x u) + fderiv ℝ F x (Z x) u := by
    have hd' := congrArg (fun L : Material →L[ℝ] Ambient => L u) (fderiv_clm_apply hF hZ)
    change fderiv ℝ W x u = F x (fderiv ℝ Z x u) + fderiv ℝ F x u (Z x) at hd'
    have hs : fderiv ℝ F x u (Z x) = fderiv ℝ F x (Z x) u :=
      (hX.contDiffAt (x := x)).isSymmSndFDerivAt (by simp) u (Z x)
    rw [hd', hs]
  have harea := area_rate hX hdet (Z x) J E hfac hE
  change (∑ i, Manifold.hessian (𝓡∂ 2) (h t ∘ s.embedding t) p (b i) (b i)) = _
  simp_rw [hess, hDW, inner_add_left, show ∀ u, F x u = E (J u) from hfac, hE]
  rw [Finset.sum_add_distrib, plane_trace J (fderiv ℝ Z x), diffusion_split hX hU hdet]
  exact (add_comm ..).trans (congrArg (· + _) harea.symm)

/- Polar and Cartesian ellipse coefficients -/

private theorem ellipse_column (A B : ℝ → ℝ) (t : ℝ) (x w : Material) :
    fderiv ℝ (ellipse A B t) x w = WithLp.toLp 2
      ![A t * w 0 * Real.cos (x 1) - A t * x 0 * Real.sin (x 1) * w 1,
        B t * w 0 * Real.sin (x 1) + B t * x 0 * Real.cos (x 1) * w 1, 0] := by
  have h0 := PiLp.hasStrictFDerivAt_apply (𝕜 := ℝ) 2 x (0 : Fin 2)
  have h1 := PiLp.hasStrictFDerivAt_apply (𝕜 := ℝ) 2 x (1 : Fin 2)
  obtain ⟨L, hL, hLw⟩ : ∃ L : Material →L[ℝ] ℝ,
      HasStrictFDerivAt (fun y => A t * y 0 * Real.cos (y 1)) L x ∧
      L w = A t * w 0 * Real.cos (x 1) - A t * x 0 * Real.sin (x 1) * w 1 :=
    ⟨_, (h0.const_mul (A t)).fun_mul h1.cos, by simp [PiLp.proj_apply]; ring⟩
  obtain ⟨R, hR, hRw⟩ : ∃ R : Material →L[ℝ] ℝ,
      HasStrictFDerivAt (fun y => B t * y 0 * Real.sin (y 1)) R x ∧
      R w = B t * w 0 * Real.sin (x 1) + B t * x 0 * Real.cos (x 1) * w 1 :=
    ⟨_, (h0.const_mul (B t)).fun_mul h1.sin, by simp [PiLp.proj_apply]; ring⟩
  have h : HasStrictFDerivAt (ellipse A B t)
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.pi ![L, R, 0]) x := by
    refine hasStrictFDerivAt_euclidean.mpr fun i => ?_
    fin_cases i
    exacts [hL, hR, hasStrictFDerivAt_const _ _]
  rw [h.hasFDerivAt.fderiv]
  ext i
  fin_cases i
  exacts [hLw, hRw, rfl]

private theorem ellipse_det (A B : ℝ → ℝ) (t : ℝ) (x : Material) :
    (metricTensor (ellipse A B) t x).det = A t ^ 2 * B t ^ 2 * x 0 ^ 2 := by
  simp only [Matrix.det_fin_two, metricTensor, ellipse_column, PiLp.inner_apply, Real.inner_apply]
  simp [Fin.sum_univ_succ]
  linear_combination (A t ^ 2 * B t ^ 2 * x 0 ^ 2 * (Real.sin (x 1) ^ 2 + Real.cos (x 1) ^ 2 +
    1)) * Real.sin_sq_add_cos_sq (x 1)

/-- The Cartesian ellipse map with axes `a` and `b` as a continuous linear map. -/
private def cartesianMap (a b : ℝ) : Material →L[ℝ] Ambient :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi ![a • EuclideanSpace.proj 0, b • EuclideanSpace.proj 1, 0]

/-- At each time the Cartesian ellipse map is the linear map given by its axes. -/
private theorem cartesian_eq_map (A B : ℝ → ℝ) (t : ℝ) :
    cartesianEllipse A B t = cartesianMap (A t) (B t) := by
  funext z
  ext i
  fin_cases i <;> rfl

private theorem cartesian_column (A B : ℝ → ℝ) (t : ℝ) (x w : Material) :
    fderiv ℝ (cartesianEllipse A B t) x w = cartesianEllipse A B t w := by
  rw [cartesian_eq_map, ContinuousLinearMap.fderiv]

private theorem cartesian_metric (A B : ℝ → ℝ) (t : ℝ) (x : Material) :
    metricTensor (cartesianEllipse A B) t x = Matrix.diagonal ![A t ^ 2, B t ^ 2] := by
  ext i j
  simp only [metricTensor, cartesian_column, cartesianEllipse, PiLp.inner_apply, Real.inner_apply]
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, Fin.sum_univ_succ, sq]

private theorem ellipse_axes_smooth {A B : ℝ → ℝ}
    (hX : ContDiffOn ℝ ∞ (fun z : ℝ × Material => ellipse A B z.1 z.2) (Ici 0 ×ˢ univ)) :
    ContDiffOn ℝ ∞ A (Ici 0) ∧ ContDiffOn ℝ ∞ B (Ici 0) := by
  have hw (w : Material) (i : Fin 3) : ContDiffOn ℝ ∞ (fun τ => ellipse A B τ w i) (Ici 0) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).contDiff.comp_contDiffOn
      (hX.comp (f := fun τ => (τ,w)) (contDiffOn_id.prodMk contDiffOn_const) (fun _ hτ =>
        ⟨hτ,trivial⟩)))
  constructor
  · simpa [ellipse] using hw (WithLp.toLp 2 ![1,0]) 0
  · simpa [ellipse] using hw (WithLp.toLp 2 ![1,Real.pi / 2]) 1

/-- For axes `A`, `B` positive and differentiable on `[0, ∞)`, a parametrization `X` whose area
density at `x` is `A τ * B τ * C` for all `τ ≥ 0`, with `C > 0`, has dilution at `x` and `t ≥ 0`
equal to the axis dilution. -/
private theorem dilution_of_area {X : ℝ → Material → Ambient} {A B : ℝ → ℝ} {t C : ℝ} {x : Material}
    (hp : ∀ τ, 0 ≤ τ → 0 < A τ ∧ 0 < B τ) (ha : DifferentiableOn ℝ A (Ici 0))
    (hb : DifferentiableOn ℝ B (Ici 0)) (ht : 0 ≤ t) (hC : 0 < C)
    (harea : ∀ τ, 0 ≤ τ → areaDensity X τ x = A τ * B τ * C) :
    dilution X t x = axisDilution A B t := by
  have Hd := ((((ha t ht).hasDerivWithinAt.mul (hb t ht).hasDerivWithinAt).mul_const C).log
    (mul_ne_zero (mul_ne_zero (hp t ht).1.ne' (hp t ht).2.ne') hC.ne')).derivWithin
      (uniqueDiffOn_Ici 0 t ht)
  simp only [Pi.mul_apply] at Hd
  rw [dilution, derivWithin_congr (fun τ hτ => congrArg Real.log (harea τ hτ))
    (congrArg Real.log (harea t ht)), Hd, axisDilution]
  field_simp [(hp t ht).1.ne', (hp t ht).2.ne', hC.ne']

private theorem ellipse_dilution (A B : ℝ → ℝ) {t : ℝ} (x : Material)
    (hp : ∀ τ, 0 ≤ τ → 0 < A τ ∧ 0 < B τ) (ha : DifferentiableOn ℝ A (Ici 0))
      (hb : DifferentiableOn ℝ B (Ici 0))
    (ht : 0 ≤ t) (hx : x 0 ≠ 0) : dilution (ellipse A B) t x = axisDilution A B t := by
  refine dilution_of_area hp ha hb ht (abs_pos.mpr hx) fun τ hτ => ?_
  rw [areaDensity, ellipse_det, abs_of_nonneg (by positivity), ← mul_pow, ← mul_pow,
    Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (mul_pos (hp τ hτ).1 (hp τ hτ).2)]

private theorem cartesian_area {A B : ℝ → ℝ} {t : ℝ} (ha : 0 < A t) (hb : 0 < B t) (x : Material) :
    areaDensity (cartesianEllipse A B) t x = A t * B t := by
  rw [areaDensity, cartesian_metric, Matrix.det_diagonal]
  simp [Fin.prod_univ_succ, ← mul_pow, Real.sqrt_sq_eq_abs, abs_of_pos (mul_pos ha hb)]

private theorem cartesian_dilution (A B : ℝ → ℝ) {t : ℝ} (x : Material)
    (hp : ∀ τ, 0 ≤ τ → 0 < A τ ∧ 0 < B τ) (ha : DifferentiableOn ℝ A (Ici 0))
      (hb : DifferentiableOn ℝ B (Ici 0))
    (ht : 0 ≤ t) : dilution (cartesianEllipse A B) t x = axisDilution A B t :=
  dilution_of_area hp ha hb ht one_pos fun τ hτ => by
    rw [cartesian_area (hp τ hτ).1 (hp τ hτ).2, mul_one]

private theorem cartesian_inverse {A B : ℝ → ℝ} {t : ℝ} (ha : 0 < A t) (hb : 0 < B t)
    (x : Material) :
    (metricTensor (cartesianEllipse A B) t x)⁻¹ = Matrix.diagonal ![(A t ^ 2)⁻¹, (B t ^ 2)⁻¹] := by
  rw [cartesian_metric]
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ha.ne', hb.ne']

private theorem cartesian_diffusion (A B : ℝ → ℝ) {t : ℝ} (ha : 0 < A t) (hb : 0 < B t)
    (h : Material → ℝ) (hh : ContDiff ℝ 2 h) (x : Material) :
    coordinateDiffusion (cartesianEllipse A B) h t x =
      spatialDerivative (fun y => spatialDerivative h 0 y) 0 x / A t ^ 2 +
      spatialDerivative (fun y => spatialDerivative h 1 y) 1 x / B t ^ 2 := by
  have scaled (i : Fin 2) (c : ℝ) : spatialDerivative (fun y => c * spatialDerivative h i y) i x =
    c * spatialDerivative (spatialDerivative h i) i x :=
    congrArg (fun L : Material →L[ℝ] ℝ => L (EuclideanSpace.single i 1))
      (fderiv_const_mul (spatial_differentiable hh i x) c)
  have zeroTerm (i : Fin 2) : spatialDerivative (fun _ => 0) i x = 0 := by simp [spatialDerivative]
  rw [coordinateDiffusion]
  simp only [cartesian_area ha hb, cartesian_inverse ha hb, Fin.sum_univ_two,
    Matrix.diagonal_apply_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.diagonal_apply_ne _ (by decide :
      (0 : Fin 2) ≠ 1),
    Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0), mul_zero, zero_mul]
  simp only [zeroTerm, zero_add, add_zero, scaled]
  field_simp [ha.ne', hb.ne']

private theorem cartesian_flux {A B : ℝ → ℝ} {t : ℝ} (ha : 0 < A t) (hb : 0 < B t) (h : Material →
    ℝ) (x ν : Material) :
    coordinateFlux (cartesianEllipse A B) h t x ν = ν 0 / A t ^ 2 * spatialDerivative h 0 x +
      ν 1 / B t ^ 2 * spatialDerivative h 1 x := by
  simp [coordinateFlux, cartesian_inverse ha hb, Fin.sum_univ_two, Matrix.diagonal, div_eq_mul_inv]

private theorem flat_laplace (h : Material → ℝ) (hh : ContDiff ℝ 2 h) (x : Material) :
    Manifold.laplacian 𝓘(ℝ, Material) h x = spatialDerivative (fun y =>
      spatialDerivative h 0 y) 0 x +
      spatialDerivative (fun y => spatialDerivative h 1 y) 1 x := by
  have hd := (hh.fderiv_right (m := 1) (by decide)).differentiable (by decide) x
  rw [Manifold.laplacian_vectorSpace_eq_laplacian h x hd,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis h (EuclideanSpace.basisFun
      (Fin 2) ℝ)]
  have he (i : Fin 2) : spatialDerivative (fun y => spatialDerivative h i y) i x =
      fderiv ℝ (fderiv ℝ h) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
    let e : Material := EuclideanSpace.single i 1
    have hL := congrArg (fun L : Material →L[ℝ] ℝ => L e) (((ContinuousLinearMap.apply ℝ ℝ
      e).hasFDerivAt.comp x hd.hasFDerivAt).fderiv)
    exact hL
  simp [Fin.sum_univ_two, iteratedFDeriv_two_apply, he]

/- The closed disk, its boundary and the radial derivative -/

private def fromPolar (x : Material) : Material := WithLp.toLp 2 ![x 0 * Real.cos (x 1),
    x 0 * Real.sin (x 1)]

private def polarBox := rectangle (WithLp.toLp 2 ![0, 0]) (WithLp.toLp 2 ![1, 2 * Real.pi])

private theorem polar_sq (x : Material) : (fromPolar x) 0 ^ 2 + (fromPolar x) 1 ^ 2 = x 0 ^ 2 := by
  change (x 0 * Real.cos (x 1)) ^ 2 + (x 0 * Real.sin (x 1)) ^ 2 = _
  linear_combination (x 0 ^ 2) * Real.sin_sq_add_cos_sq (x 1)

/-- The Cartesian ellipse map in polar coordinates is the polar ellipse map. -/
private theorem cartesian_fromPolar (A B : ℝ → ℝ) (t : ℝ) (x : Material) :
    cartesianEllipse A B t (fromPolar x) = ellipse A B t x := by
  ext i
  fin_cases i <;> simp [cartesianEllipse, fromPolar, ellipse, mul_assoc]

private theorem polar_range : fromPolar '' polarBox = unitDisk := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hr : 0 ≤ x 0 ∧ x 0 ≤ 1 := hx 0
    change (fromPolar x) 0 ^ 2 + (fromPolar x) 1 ^ 2 ≤ 1
    rw [polar_sq]
    nlinarith [mul_nonneg (sub_nonneg.mpr hr.2) (by linarith : 0 ≤ 1 + x 0)]
  · intro hy
    let z : ℂ := ⟨y 0, y 1⟩
    obtain ⟨θ, hθ, he⟩ := (show Function.Periodic (fun θ => (Real.cos θ, Real.sin θ)) (2 * Real.pi)
      from fun θ => by simp).exists_mem_Ico₀ Real.two_pi_pos z.arg
    let w : Material := WithLp.toLp 2 ![‖z‖, θ]
    have hz : ‖z‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
      rw [Complex.sq_norm]
      change y 0 * y 0 + y 1 * y 1 = _
      ring
    have hr : ‖z‖ ≤ 1 := by
      change y 0 ^ 2 + y 1 ^ 2 ≤ 1 at hy
      nlinarith [norm_nonneg z]
    refine ⟨w, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact ⟨norm_nonneg _, hr⟩
      · exact ⟨hθ.1, hθ.2.le⟩
    · obtain ⟨hc, hs⟩ := Prod.mk.inj he
      ext i
      fin_cases i
      · change ‖z‖ * Real.cos θ = y 0
        rw [← hc]; exact Complex.norm_mul_cos_arg _
      · change ‖z‖ * Real.sin θ = y 1
        rw [← hs]; exact Complex.norm_mul_sin_arg _

private theorem disk_eq_ball : unitDisk = Metric.closedBall (0 : Material) 1 := by
  rw [EuclideanSpace.closedBall_zero_eq 1 zero_le_one]
  simp only [unitDisk, Fin.sum_univ_two, one_pow]

private theorem disk_unique : UniqueDiffOn ℝ unitDisk := by
  rw [disk_eq_ball]
  exact uniqueDiffOn_convex (convex_closedBall ..) (by rw [interior_closedBall _ one_ne_zero]; exact
    ⟨0, Metric.mem_ball_self one_pos⟩)

private theorem cartesian_param (s : GrowingSurface M)
    (A B : ℝ → ℝ) (χ : Material → M)
    (hpar : ∀ t, 0 ≤ t → ∀ x ∈ polarBox, ellipse A B t x = s.embedding t (χ x)) :
    ∃ ψ : Material → M, ContinuousOn ψ unitDisk ∧
      (∀ t, 0 ≤ t → ∀ y ∈ unitDisk, cartesianEllipse A B t y = s.embedding t (ψ y)) ∧
      ∀ x ∈ polarBox, ψ (fromPolar x) = χ x := by
  classical
  have hs : ∀ y ∈ unitDisk, ∃ x ∈ polarBox, fromPolar x = y := by rw [← polar_range]; exact fun _ h
    => h
  let ψ := fun y => if h : y ∈ unitDisk then χ (hs y h).choose else χ 0
  have hψ (t : ℝ) (ht : 0 ≤ t) (y : Material) (hy : y ∈ unitDisk) :
      cartesianEllipse A B t y = s.embedding t (ψ y) := by
    simp only [ψ, dite_eq_left hy]
    obtain ⟨hw, hwy⟩ := (hs y hy).choose_spec
    exact (congrArg (cartesianEllipse A B t) hwy.symm).trans
      ((cartesian_fromPolar ..).trans (hpar _ ht _ hw))
  refine ⟨ψ, ?_, hψ, ?_⟩
  · have hc : Continuous (cartesianEllipse A B 0) := by
      rw [cartesian_eq_map]
      exact ContinuousLinearMap.continuous _
    apply (s.embedded 0 le_rfl).continuousOn_iff.mpr
    exact hc.continuousOn.congr fun y hy => (hψ 0 le_rfl y hy).symm
  · intro x hx
    apply (s.embedded 0 le_rfl).injective
    rw [← hψ 0 le_rfl _ (polar_range ▸ mem_image_of_mem fromPolar hx), cartesian_fromPolar,
      hpar _ le_rfl _ hx]

private def diskProjection (a b : ℝ) : Ambient →L[ℝ] Material :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi ![a⁻¹ • EuclideanSpace.proj 0, b⁻¹ • EuclideanSpace.proj 1]

private theorem diskProjection_left {A B : ℝ → ℝ} {t : ℝ} (ha : 0 < A t) (hb : 0 < B t)
    (y : Material) :
    diskProjection (A t) (B t) (cartesianEllipse A B t y) = y := by
  ext i
  fin_cases i <;> simp [diskProjection, cartesianEllipse, ha.ne', hb.ne']

private theorem cartesian_smooth_time {A B : ℝ → ℝ} (ha : ContDiffOn ℝ ∞ A (Ici 0))
    (hb : ContDiffOn ℝ ∞ B (Ici 0)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Material => cartesianEllipse A B z.1 z.2) (Ici 0 ×ˢ univ) := by
  apply (contDiffOn_piLp 2).mpr
  intro i
  fin_cases i
  · exact (ha.comp contDiffOn_fst mapsTo_fst_prod).mul (((EuclideanSpace.proj (𝕜 := ℝ) (ι :=
      Fin 2) 0).contDiff.comp contDiff_snd).contDiffOn)
  · exact (hb.comp contDiffOn_fst mapsTo_fst_prod).mul (((EuclideanSpace.proj (𝕜 := ℝ) (ι :=
      Fin 2) 1).contDiff.comp contDiff_snd).contDiffOn)
  · exact contDiffOn_const

private theorem cartesian_regular {A B : ℝ → ℝ} {t : ℝ} (ha : 0 < A t) (hb : 0 < B t)
    (y : Material) :
    Function.Injective (fderiv ℝ (cartesianEllipse A B t) y) := by
  intro u v huv
  rw [cartesian_column, cartesian_column] at huv
  have h0 := congrArg (diskProjection (A t) (B t)) huv
  exact (diskProjection_left ha hb u).symm.trans (h0.trans (diskProjection_left ha hb v))

private theorem norm_sq_material (y : Material) : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

omit [IsManifold (𝓡∂ 2) ∞ M] in
private theorem disk_boundary {ψ : Material → M} {P : M → Material}
    (hP : MDifferentiable (𝓡∂ 2) 𝓘(ℝ, Material) P) (hall : ∀ p, P p ∈ unitDisk)
    (hinv : EqOn (P ∘ ψ) id unitDisk) {x : Material} (hx : x ∈ unitDisk)
    (hψ : MDifferentiableWithinAt 𝓘(ℝ, Material) (𝓡∂ 2) ψ unitDisk x) :
    (𝓡∂ 2).IsBoundaryPoint (ψ x) ↔ x 0 ^ 2 + x 1 ^ 2 = 1 := by
  let p := ψ x
  let J := mfderivWithin 𝓘(ℝ, Material) (𝓡∂ 2) ψ unitDisk x
  let D := mvfderiv (𝓡∂ 2) P p
  have heq (w : Material) : w = D (J w) := by
    have h := fderivWithin_comp_coord (hP p) hψ (disk_unique x hx) w
    rw [fderivWithin_congr hinv (hinv hx), fderivWithin_id (disk_unique x hx)] at h
    exact h
  have hJ : Function.Surjective J := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := J.toLinearMap) rfl).mp (fun u v h => (heq u).trans ((congrArg D h).trans (heq v).symm))
  have hD : Function.Surjective D := fun w => ⟨J w, (heq w).symm⟩
  have hball : ∀ y : Material, y ∈ interior unitDisk ↔ ‖y‖ < 1 := by
    intro y
    rw [disk_eq_ball, interior_closedBall _ one_ne_zero, Metric.mem_ball, dist_zero_right]
  constructor
  · intro hb
    by_contra hne
    have hlt : ‖x‖ < 1 := by
      change x 0 ^ 2 + x 1 ^ 2 ≤ 1 at hx
      nlinarith [norm_nonneg x, norm_sq_material x, lt_of_le_of_ne hx hne]
    have hn := mem_interior_iff_mem_nhds.mp ((hball x).mpr hlt)
    have hd := hψ.mdifferentiableAt hn
    have hs : Function.Surjective (mfderiv 𝓘(ℝ, Material) (𝓡∂ 2) ψ x) := by
      simpa only [J, mfderivWithin_of_mem_nhds hn] using hJ
    exact (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint (ψ x)).mp
      (hd.isInteriorPoint_of_surjective_mfderiv hs BoundarylessManifold.isInteriorPoint)) hb
  · intro hx₁
    apply ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint (ψ x)).mpr
    intro hi
    let c := extChartAt (𝓡∂ 2) p
    have hn : range (𝓡∂ 2) ∈ 𝓝 (c p) := mem_interior_iff_mem_nhds.mp hi
    have hp' := (hP p).differentiableWithinAt_writtenInExtChartAt.differentiableAt hn
    have hf : Function.Surjective (fderiv ℝ (writtenInExtChartAt (𝓡∂ 2) 𝓘(ℝ,
      Material) p P) (c p)) := by
      rw [show D = _ from (hP p).mvfderiv, fderivWithin_of_mem_nhds hn] at hD
      exact hD
    have hmem := hp'.mem_interior_convex_of_surjective_fderiv (u := univ) (s := unitDisk) univ_mem
      (by rw [disk_eq_ball]; exact convex_closedBall ..)
      (by rw [disk_eq_ball]; exact Metric.isClosed_closedBall)
      ⟨0, (hball _).mpr (by simp)⟩ (fun y _ => hall (c.symm y)) hf
    have hpx : P p = x := hinv hx
    change (P (c.symm (c p))) ∈ interior unitDisk at hmem
    rw [show c.symm (c p) = p from extChartAt_to_inv _, hpx] at hmem
    nlinarith [(hball x).mp hmem, norm_sq_material x, norm_nonneg x]

private theorem conormal_exists (m : SurfaceMetric M) {p : M} (hp : (𝓡∂ 2).IsBoundaryPoint p) :
    ∃ n, IsUnitOutwardConormal m p n := by
  let metricBundle : RiemannianBundle (fun q : M => TangentSpace (𝓡∂ 2) q) := ⟨m.toRiemannianMetric⟩
  let C := mvfderiv (𝓡∂ 2) (extChartAt (𝓡∂ 2) p) p
  let L := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) ∘L C
  let v := (InnerProductSpace.toDual ℝ (TangentSpace (𝓡∂ 2) p)).symm L
  have he (w) : inner ℝ v w = L w := InnerProductSpace.toDual_symm_apply ..
  let w₀ : TangentSpace (𝓡∂ 2) p := (EuclideanSpace.single 0 (1 : ℝ) : Material)
  have hL : L w₀ = 1 := by
    dsimp only [L, C, mvfderiv, ContinuousLinearMap.comp_apply]
    rw [mfderiv_extChartAt_self]
    change (EuclideanSpace.single 0 (1 : ℝ) : Material) 0 = 1
    simp
  have hv : v ≠ 0 := by
    intro e
    have H := he w₀
    rw [e, inner_zero_left, hL] at H
    norm_num at H
  have hn := norm_pos_iff.mpr hv
  have hLv : L v = ‖v‖ ^ 2 := (he v).symm.trans (real_inner_self_eq_norm_sq _)
  refine ⟨(-‖v‖⁻¹ : ℝ) • v, hp, ?_, ?_, ?_⟩
  · simp [norm_smul, hv]
  · change L ((-‖v‖⁻¹ : ℝ) • v) < 0
    rw [map_smul, smul_eq_mul, hLv]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (inv_pos.mpr hn)) (sq_pos_of_pos hn)
  · intro w hw
    change L w = 0 at hw
    rw [real_inner_smul_left, he, hw, mul_zero]

private theorem disk_flux_zero (s : GrowingSurface M) {ψ : Material →
    M} (hψ : ContinuousOn ψ unitDisk)
    {Y : ℝ → Material → Ambient} {t : ℝ} (ht : 0 ≤ t) {x : Material} (hx : x ∈ unitDisk)
    (hpar : EqOn (s.embedding t ∘ ψ) (Y t) unitDisk) (hY : DifferentiableAt ℝ (Y t) x)
    (hreg : Function.Injective (fderiv ℝ (Y t) x)) (h : ℝ → Ambient → ℝ) (hh : ClassicalSpecies h)
    (hphysical : ∀ n, IsUnitOutwardConormal (s.metric t) (ψ x) n →
      inner ℝ (mvfderiv (𝓡∂ 2) (s.embedding t) (ψ x) n) (surfaceGradient s h t (ψ x)) = 0)
    (hboundary : (𝓡∂ 2).IsBoundaryPoint (ψ x)) (hx₁ : x 0 ^ 2 + x 1 ^ 2 = 1) :
    coordinateFlux Y (pullback Y h t) t x x = 0 := by
  obtain ⟨n, hn⟩ := conormal_exists (s.metric t) hboundary
  let N := mvfderiv (𝓡∂ 2) (s.embedding t) (ψ x) n
  let ν := coordinateNormal Y t x N
  obtain ⟨hu, hout⟩ := normalized_outward_on s disk_unique
    (by rw [disk_eq_ball]; exact convex_closedBall ..) hψ ht hx hpar hY hreg hn
  change ‖ν‖ = 1 at hu
  have hνd : ν ∈ unitDisk := by rw [disk_eq_ball, Metric.mem_closedBall, dist_zero_right, hu]
  have hsupport := hout ν hνd
  change inner ℝ ν (ν - x) ≤ 0 at hsupport
  rw [inner_sub_right, real_inner_self_eq_norm_sq, hu] at hsupport
  have hs : ν = x := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    have ht' := norm_sub_sq_real ν x
    rw [hu, norm_sq_material x, hx₁] at ht'
    nlinarith [norm_nonneg (ν - x)]
  obtain ⟨z, hz, hpair⟩ := gradient_coordinates_on s disk_unique hψ ht hx hpar hY hreg h hh
  have hcoord := coordinate_flux_pairing hreg N hpair
  change coordinateFlux Y (pullback Y h t) t x ν = _ at hcoord
  rwa [hs, hz, hphysical n hn, mul_zero] at hcoord

private theorem evolution_on (s : GrowingSurface M) {S : Set Material} (hs : UniqueDiffOn ℝ S)
    {χ : Material → M} (hχ : ContinuousOn χ S) {X : ℝ → Material → Ambient}
    (hparam : ∀ t, 0 ≤ t → ∀ x ∈ S, X t x = s.embedding t (χ x))
    (hX : ContDiffOn ℝ ∞ (fun z : ℝ × Material => X z.1 z.2) (Ici 0 ×ˢ univ))
    {t : ℝ} (ht : 0 ≤ t) {x : Material} (hx : x ∈ S) (hreg : Function.Injective (fderiv ℝ (X t) x))
    (h : ℝ → Ambient → ℝ) (hh : ClassicalSpecies h) (δ r : ℝ)
    (hm : eulerianDerivative s h t (χ x) + surfaceDivergence s t
      (fun q => h t (s.embedding t q) • velocity s t q) (χ x) = δ * surfaceLaplacian s h t (χ x) +
        r) :
    derivWithin (fun τ => pullback X h τ x) (Ici 0) t = δ * coordinateDiffusion X
      (pullback X h t) t x -
      dilution X t x * pullback X h t x + r :=
  evolution_from_laplacian s (fun τ hτ => hparam τ hτ x hx) ht h hh δ r hm
    (divergence_eq_dilution_on s hs hχ hparam hX ht hx hreg)
    (coordinate_laplacian_on s hs hχ ht (slice_smooth hX ht)
      (fun y hy => (hparam t ht y hy).symm) hx hreg h hh)

private theorem disk_points (s : GrowingSurface M) {A B : ℝ → ℝ} (hp : ∀ t, 0 ≤ t → 0 < A t ∧
    0 < B t)
    {χ ψ : Material → M} (hcover : χ '' polarBox = univ) (hψ : ContinuousOn ψ unitDisk)
    (hparam : ∀ t, 0 ≤ t → ∀ x ∈ polarBox, ellipse A B t x = s.embedding t (χ x))
    (hYparam : ∀ t, 0 ≤ t → ∀ y ∈ unitDisk, cartesianEllipse A B t y = s.embedding t (ψ y))
    (hY : ContDiff ℝ ∞ (cartesianEllipse A B 0)) :
    ∀ y ∈ unitDisk, (𝓡∂ 2).IsBoundaryPoint (ψ y) ↔ y 0 ^ 2 + y 1 ^ 2 = 1 := by
  let L := diskProjection (A 0) (B 0)
  let P := L ∘ s.embedding 0
  have hp₀ := hp 0 le_rfl
  have hP : MDifferentiable (𝓡∂ 2) 𝓘(ℝ, Material) P :=
    (L.contDiff.contMDiff.comp (embedding_space_smooth s 0 le_rfl)).mdifferentiable (by simp)
  have inv : EqOn (P ∘ ψ) id unitDisk := by
    intro y hy
    change L (s.embedding 0 (ψ y)) = y
    rw [← hYparam _ le_rfl _ hy]
    exact diskProjection_left hp₀.1 hp₀.2 y
  have allP (p : M) : P p ∈ unitDisk := by
    obtain ⟨x, hx, rfl⟩ := (hcover ▸ mem_univ p : p ∈ χ '' polarBox)
    change L (s.embedding 0 (χ x)) ∈ unitDisk
    rw [← hparam _ le_rfl _ hx, ← cartesian_fromPolar, show L (cartesianEllipse A B 0
      (fromPolar x)) = fromPolar x from diskProjection_left hp₀.1 hp₀.2 _]
    exact polar_range ▸ mem_image_of_mem fromPolar hx
  intro y hy
  exact disk_boundary hP allP inv hy (coord_mdifferentiable s (t := 0) le_rfl hy (hψ y hy)
    ((hY.differentiable (by simp) y).differentiableWithinAt) (fun z hz =>
      (hYparam 0 le_rfl z hz).symm))

private theorem polar_radial {A : ℝ → ℝ} {h : ℝ → Ambient → ℝ} (hh : ClassicalSpecies h) {t : ℝ}
    (ht : 0 ≤ t)
    (hA : 0 < A t) (x : Material) (hx : x 0 = 1)
    (hX : DifferentiableAt ℝ (ellipse A A t) x)
    (hY : DifferentiableAt ℝ (cartesianEllipse A A t) (fromPolar x))
    (hfl : let y := fromPolar x; let U := pullback (cartesianEllipse A A) h t
      y 0 / A t ^ 2 * spatialDerivative U 0 y + y 1 / A t ^ 2 * spatialDerivative U 1 y = 0) :
    spatialDerivative (pullback (ellipse A A) h t) 0 x = 0 := by
  let y := fromPolar x
  let U := pullback (cartesianEllipse A A) h t
  let e : Material := EuclideanSpace.single 0 1
  have he : cartesianEllipse A A t y = ellipse A A t x := cartesian_fromPolar A A t x
  have hr : fderiv ℝ (ellipse A A t) x e = fderiv ℝ (cartesianEllipse A A t) y y := by
    rw [ellipse_column, cartesian_column]
    simp [e, y, fromPolar, cartesianEllipse, hx]
  have hs := (hh.2 t ht).differentiable (by decide)
  have hrad : spatialDerivative (pullback (ellipse A A) h t) 0 x = fderiv ℝ U y y := by
    change (fderiv ℝ (h t ∘ ellipse A A t) x) e = (fderiv ℝ (h t ∘ cartesianEllipse A A t) y) y
    rw [fderiv_comp x (hs _) hX, fderiv_comp y (hs _) hY, he, ContinuousLinearMap.comp_apply, hr]
    rfl
  rw [hrad]
  have hlin : fderiv ℝ U y y = y 0 * spatialDerivative U 0 y + y 1 * spatialDerivative U 1 y := by
    conv_lhs => arg 2; rw [← expand_material y]
    simp [Fin.sum_univ_two, spatialDerivative]
  rw [hlin]
  change y 0 / A t ^ 2 * spatialDerivative U 0 y + y 1 / A t ^ 2 * spatialDerivative U 1 y =
    0 at hfl
  field_simp [hA.ne'] at hfl
  linarith

end

-- `[CompactSpace M]` and `[T2Space M]` are frozen binders of the wanted statement.
/-- Pull-back of the two-species conservation law on a smoothly dilating compact surface,
including material differentiation, area dilution, the Laplace-Beltrami coordinate formula,
and zero conormal flux. The induced metric may be nonorthogonal. Coordinates are regular
almost everywhere; periodic seams and collapsed centres need not be physical boundaries.

The surface is represented by a fixed material manifold and a moving embedding. Smooth
extensions of the parametrization and classical ambient extensions of the concentrations
implement derivatives up to the domain boundary. Eulerian differentiation uses the normal motion
of the surface.
Time derivatives at zero are right derivatives. A material unit normal is the normalized
pull-back of a physical conormal covector; it is asserted to point outward in the rectangle.

The ellipse specialization includes its polar determinant, Cartesian anisotropic diffusion
and boundary flux, and the isotropic disk equation and polar radial Neumann condition.
Positive ellipse axes are the lengths of its semiaxes; no positivity of the concentrations
or orthogonality of the general coordinates is required.

The credited equations of Section 2 do not state the pulled-back boundary condition or the
coordinate normal, the identification of the edge alpha = 1 as the boundary, the Cartesian form
of the ellipse system and of its boundary condition, the disk equation with the Cartesian
Laplacian, or the radial Neumann condition; Equation 17 as printed omits the diffusion
coefficients delta_1, delta_2 that Equations 6 and 25 carry.

Source: A. L. Krause, M. A. Ellis and R. A. Van Gorder, "Influence of curvature, growth,
and anisotropy on the evolution of Turing patterns on growing manifolds", Bulletin of
Mathematical Biology (2018), Section 2, Equations 2, 4-17 and 19-26,
https://doi.org/10.1007/s11538-018-0535-y. -/
@[nolint unusedArguments]
public theorem pullback_system {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    [CompactSpace M] [T2Space M]
    (s : GrowingSurface M) (a b : Material) (hab : ∀ i, a i < b i)
    (χ : Material → M) (hχ : ContinuousOn χ (rectangle a b))
    (hcover : χ '' rectangle a b = univ)
    (X : ℝ → Material → Ambient)
    (hparam : ∀ t, 0 ≤ t → ∀ x ∈ rectangle a b, X t x = s.embedding t (χ x))
    (hX : ContDiffOn ℝ ∞ (fun z : ℝ × Material => X z.1 z.2) (Ici 0 ×ˢ univ))
    (hregular : ∀ t, 0 ≤ t → ∀ᵐ x ∂volume.restrict (rectangle a b),
      Function.Injective (fderiv ℝ (X t) x))
    (hdilation : ∃ (X₀ : Material → Ambient) (d : ℝ → Fin 3 → ℝ),
      ∀ t, 0 ≤ t → ∀ x ∈ rectangle a b, ∀ k, X t x k = d t k * X₀ x k)
    (u v : ℝ → Ambient → ℝ) (hu : ClassicalSpecies u) (hv : ClassicalSpecies v)
    (δ₁ δ₂ : ℝ) (f g : ℝ → ℝ → ℝ)
    (hmodel : ∀ t, 0 ≤ t → ∀ p : M,
      (eulerianDerivative s u t p + surfaceDivergence s t
        (fun q => u t (s.embedding t q) • velocity s t q) p =
        δ₁ * surfaceLaplacian s u t p + f (u t (s.embedding t p)) (v t (s.embedding t p))) ∧
      (eulerianDerivative s v t p + surfaceDivergence s t
        (fun q => v t (s.embedding t q) • velocity s t q) p =
        δ₂ * surfaceLaplacian s v t p + g (u t (s.embedding t p)) (v t (s.embedding t p))))
    (hflux : ∀ t, 0 ≤ t → ∀ (p : M) (n : TangentSpace (𝓡∂ 2) p),
      IsUnitOutwardConormal (s.metric t) p n →
      inner ℝ (mvfderiv (𝓡∂ 2) (s.embedding t) p n) (surfaceGradient s u t p) = 0 ∧
      inner ℝ (mvfderiv (𝓡∂ 2) (s.embedding t) p n) (surfaceGradient s v t p) = 0) :
    (∀ t, 0 ≤ t → ∀ x ∈ rectangle a b,
      Function.Injective (fderiv ℝ (X t) x) →
      let p := χ x
      let U := pullback X u
      let V := pullback X v
      (derivWithin (fun τ => U τ x) (Ici 0) t = eulerianDerivative s u t p +
        inner ℝ (velocity s t p) (surfaceGradient s u t p)) ∧
      (derivWithin (fun τ => V τ x) (Ici 0) t = eulerianDerivative s v t p +
        inner ℝ (velocity s t p) (surfaceGradient s v t p)) ∧
      (velocity s t p = derivWithin (fun τ => X τ x) (Ici 0) t) ∧
      (surfaceDivergence s t (velocity s t) p = dilution X t x) ∧
      (surfaceLaplacian s u t p = coordinateDiffusion X (U t) t x) ∧
      (surfaceLaplacian s v t p = coordinateDiffusion X (V t) t x) ∧
      (derivWithin (fun τ => U τ x) (Ici 0) t =
        δ₁ * coordinateDiffusion X (U t) t x - dilution X t x * U t x + f (U t x) (V t x)) ∧
      (derivWithin (fun τ => V τ x) (Ici 0) t =
        δ₂ * coordinateDiffusion X (V t) t x - dilution X t x * V t x + g (U t x) (V t x)) ∧
      ∀ n : TangentSpace (𝓡∂ 2) p, IsUnitOutwardConormal (s.metric t) p n →
        let N := mvfderiv (𝓡∂ 2) (s.embedding t) p n
        let ν := coordinateNormal X t x N
        ‖ν‖ = 1 ∧ (∀ y ∈ rectangle a b, inner ℝ ν (y - x) ≤ 0) ∧
        (inner ℝ N (surfaceGradient s u t p) = 0 ↔ coordinateFlux X (U t) t x ν = 0) ∧
        (inner ℝ N (surfaceGradient s v t p) = 0 ↔ coordinateFlux X (V t) t x ν = 0) ∧
        coordinateFlux X (U t) t x ν = 0 ∧ coordinateFlux X (V t) t x ν = 0) ∧
    ∀ (A B : ℝ → ℝ), (∀ t, 0 ≤ t → 0 < A t ∧ 0 < B t) →
      X = ellipse A B →
      rectangle a b = rectangle (WithLp.toLp 2 ![0, 0]) (WithLp.toLp 2 ![1, 2 * Real.pi]) →
      (∀ t, 0 ≤ t → ∀ x : Material,
        (metricTensor X t x).det = A t ^ 2 * B t ^ 2 * x 0 ^ 2 ∧
        (x 0 ≠ 0 → dilution X t x = axisDilution A B t)) ∧
      (∀ x ∈ rectangle a b, (𝓡∂ 2).IsBoundaryPoint (χ x) ↔ x 0 = 1) ∧
      (∀ t, 0 ≤ t → ∀ x ∈ unitDisk,
        let Y := cartesianEllipse A B
        let U := pullback Y u
        let V := pullback Y v
        metricTensor Y t x = Matrix.diagonal ![A t ^ 2, B t ^ 2] ∧
        (metricTensor Y t x)⁻¹ = Matrix.diagonal ![(A t ^ 2)⁻¹, (B t ^ 2)⁻¹] ∧
        dilution Y t x = axisDilution A B t ∧
        (derivWithin (fun τ => U τ x) (Ici 0) t =
          δ₁ * (spatialDerivative (fun y => spatialDerivative (U t) 0 y) 0 x / A t ^ 2 +
            spatialDerivative (fun y => spatialDerivative (U t) 1 y) 1 x / B t ^ 2) -
          axisDilution A B t * U t x + f (U t x) (V t x)) ∧
        (derivWithin (fun τ => V τ x) (Ici 0) t =
          δ₂ * (spatialDerivative (fun y => spatialDerivative (V t) 0 y) 0 x / A t ^ 2 +
            spatialDerivative (fun y => spatialDerivative (V t) 1 y) 1 x / B t ^ 2) -
          axisDilution A B t * V t x + g (U t x) (V t x)) ∧
        (x 0 ^ 2 + x 1 ^ 2 = 1 →
          x 0 / A t ^ 2 * spatialDerivative (U t) 0 x +
            x 1 / B t ^ 2 * spatialDerivative (U t) 1 x = 0 ∧
          x 0 / A t ^ 2 * spatialDerivative (V t) 0 x +
            x 1 / B t ^ 2 * spatialDerivative (V t) 1 x = 0)) ∧
      (A = B →
        (∀ t, 0 ≤ t → ∀ x ∈ unitDisk,
          let U := pullback (cartesianEllipse A B) u
          let V := pullback (cartesianEllipse A B) v
          (derivWithin (fun τ => U τ x) (Ici 0) t =
            (δ₁ / A t ^ 2) * Manifold.laplacian 𝓘(ℝ, Material) (U t) x -
            (2 * (derivWithin A (Ici 0) t / A t)) * U t x + f (U t x) (V t x)) ∧
          (derivWithin (fun τ => V τ x) (Ici 0) t =
            (δ₂ / A t ^ 2) * Manifold.laplacian 𝓘(ℝ, Material) (V t) x -
            (2 * (derivWithin A (Ici 0) t / A t)) * V t x + g (U t x) (V t x))) ∧
        ∀ t, 0 ≤ t → ∀ x ∈ rectangle a b, x 0 = 1 →
          spatialDerivative (pullback X u t) 0 x = 0 ∧
          spatialDerivative (pullback X v t) 0 x = 0) := by
  constructor
  · intro t ht x hx hreg
    let p := χ x
    have hline := fun τ hτ => hparam τ hτ x hx
    have hS := uniqueDiffOn_rectangle hab
    have hsX := slice_smooth hX ht
    have hpar : EqOn (s.embedding t ∘ χ) (X t) (rectangle a b) := fun y hy =>
      (hparam t ht y hy).symm
    have hdu := material_derivative s hline u hu ht
    have hdv := material_derivative s hline v hv ht
    have hd := divergence_eq_dilution_on s hS hχ hparam hX ht hx hreg
    have hlu := coordinate_laplacian_on s hS hχ ht hsX hpar hx hreg u hu
    have hlv := coordinate_laplacian_on s hS hχ ht hsX hpar hx hreg v hv
    obtain ⟨hmu, hmv⟩ := hmodel t ht p
    have eu := evolution_from_laplacian s hline ht u hu δ₁ _ hmu hd hlu
    have ev := evolution_from_laplacian s hline ht v hv δ₂ _ hmv hd hlv
    have hpX : X t x = s.embedding t p := hline t ht
    simp only [← hpX] at eu ev
    exact ⟨hdu, hdv, velocity_eq s hline ht, hd, hlu, hlv, eu, ev, fun n hn =>
      general_boundary s hab hχ hparam hX u v hu hv ht hx hreg hn (hflux t ht p n hn)⟩
  · intro A B hpos hEllipse hbox
    subst X
    change rectangle a b = polarBox at hbox
    rw [hbox] at hcover hparam ⊢
    obtain ⟨ha,hb⟩ := ellipse_axes_smooth hX
    have da := ha.differentiableOn (by simp)
    have db := hb.differentiableOn (by simp)
    obtain ⟨ψ,hψ,hyp,agree⟩ := cartesian_param s A B χ hparam
    let Y := cartesianEllipse A B
    have hY := cartesian_smooth_time ha hb
    have hsY (t : ℝ) (ht : 0 ≤ t) : ContDiff ℝ ∞ (Y t) := slice_smooth hY ht
    have boundary := disk_points s hpos hcover hψ hparam hyp (hsY 0 le_rfl)
    have hE (h : ℝ → Ambient → ℝ) (hh : ClassicalSpecies h) {t : ℝ} (ht : 0 ≤ t) {x : Material}
      (hx : x ∈ unitDisk)
        (δ r : ℝ) (hm : eulerianDerivative s h t (ψ x) + surfaceDivergence s t
          (fun q => h t (s.embedding t q) • velocity s t q) (ψ x) = δ * surfaceLaplacian s h t
            (ψ x) + r) :
        let U := pullback Y h
        derivWithin (fun τ => U τ x) (Ici 0) t = δ *
          (spatialDerivative (fun y => spatialDerivative (U t) 0 y) 0 x / A t ^ 2 +
           spatialDerivative (fun y => spatialDerivative (U t) 1 y) 1 x / B t ^ 2) -
           axisDilution A B t * U t x + r := by
      have heq := evolution_on s disk_unique hψ hyp hY ht hx (cartesian_regular (hpos t ht).1
        (hpos t ht).2 x) h hh δ r hm
      rw [cartesian_diffusion A B (hpos t ht).1 (hpos t ht).2 (pullback (cartesianEllipse A B) h t)
        ((hh.2 t ht).comp ((hsY t ht).of_le (by simp))) x,
          cartesian_dilution A B x hpos da db ht] at heq
      exact heq
    have hF (h : ℝ → Ambient → ℝ) (hh : ClassicalSpecies h) {t : ℝ} (ht : 0 ≤ t) {x : Material}
      (hx : x ∈ unitDisk)
        (hx₁ : x 0 ^ 2 + x 1 ^ 2 = 1) (hf : ∀ n, IsUnitOutwardConormal (s.metric t) (ψ x) n →
          inner ℝ (mvfderiv (𝓡∂ 2) (s.embedding t) (ψ x) n) (surfaceGradient s h t (ψ x)) = 0) :
        let U := pullback Y h t
        x 0 / A t ^ 2 * spatialDerivative U 0 x + x 1 / B t ^ 2 * spatialDerivative U 1 x = 0 := by
      have hf' := disk_flux_zero s hψ ht hx (fun y hy => (hyp t ht y hy).symm)
        ((hsY t ht).differentiable (by simp) x) (cartesian_regular (hpos t ht).1
          (hpos t ht).2 x) h hh hf
        ((boundary x hx).mpr hx₁) hx₁
      exact (cartesian_flux (hpos t ht).1 (hpos t ht).2 _ x x).symm.trans hf'
    refine ⟨fun t ht x => ⟨ellipse_det A B t x, ellipse_dilution A B x hpos da db ht⟩, ?_, ?_, ?_⟩
    · intro x hx
      rw [← agree x hx, boundary _ (polar_range ▸ mem_image_of_mem fromPolar hx), polar_sq]
      have hr : 0 ≤ x 0 ∧ x 0 ≤ 1 := hx 0
      constructor <;> intro H <;> nlinarith
    · intro t ht x hx
      have hm := hmodel t ht (ψ x)
      have eu := hE u hu ht hx _ _ hm.1
      have ev := hE v hv ht hx _ _ hm.2
      rw [← hyp t ht x hx] at eu ev
      exact ⟨cartesian_metric A B t x, cartesian_inverse (hpos t ht).1 (hpos t ht).2 x,
        cartesian_dilution A B x hpos da db ht, eu, ev, fun hx₁ =>
        ⟨hF u hu ht hx hx₁ (fun n hn => (hflux t ht _ n hn).1),
          hF v hv ht hx hx₁ (fun n hn => (hflux t ht _ n hn).2)⟩⟩
    · rintro rfl
      constructor
      · intro t ht x hx
        have hm := hmodel t ht (ψ x)
        have eu := hE u hu ht hx _ _ hm.1
        have ev := hE v hv ht hx _ _ hm.2
        rw [← hyp t ht x hx] at eu ev
        have hIso (h : ℝ → Ambient → ℝ) (hh : ClassicalSpecies h) (δ : ℝ) :
            let U := pullback Y h t
            δ * (spatialDerivative (fun y => spatialDerivative U 0 y) 0 x / A t ^ 2 +
              spatialDerivative (fun y => spatialDerivative U 1 y) 1 x / A t ^ 2) =
              (δ / A t ^ 2) * Manifold.laplacian 𝓘(ℝ, Material) U x := by
          dsimp only
          rw [flat_laplace (pullback Y h t) ((hh.2 t ht).comp ((hsY t ht).of_le (by simp)))]
          ring
        have haxis : axisDilution A A t = 2 * (derivWithin A (Ici 0) t / A t) :=
          by unfold axisDilution; ring
        dsimp only at eu ev
        rw [hIso u hu δ₁, haxis] at eu
        rw [hIso v hv δ₂, haxis] at ev
        exact ⟨eu, ev⟩
      · intro t ht x hx hx₁
        let y := fromPolar x
        have hy : y ∈ unitDisk := polar_range ▸ mem_image_of_mem fromPolar hx
        have hy₁ : y 0 ^ 2 + y 1 ^ 2 = 1 := by rw [polar_sq, hx₁, one_pow]
        have hcX := slice_smooth hX ht
        have hrad (k : ℝ → Ambient → ℝ) (hk : ClassicalSpecies k) :=
          polar_radial hk ht (hpos t ht).1 x hx₁ (hcX.differentiable (by simp) x)
            ((hsY t ht).differentiable (by simp) y)
        exact ⟨hrad u hu (hF u hu ht hy hy₁ (fun n hn => (hflux t ht _ n hn).1)),
          hrad v hv (hF v hv ht hy hy₁ (fun n hn => (hflux t ht _ n hn).2))⟩

end

end WantedExt.Biology.ReactionDiffusionGrowingManifoldWanted
