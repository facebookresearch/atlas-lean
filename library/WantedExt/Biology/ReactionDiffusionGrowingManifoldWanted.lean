/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.Manifold.Riemannian.Laplacian
public import MathlibExt.Analysis.Matrix.DeterminantDerivative
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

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
public theorem_wanted pullback_system {M : Type*} [TopologicalSpace M]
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
          spatialDerivative (pullback X v t) 0 x = 0)

end

end WantedExt.Biology.ReactionDiffusionGrowingManifoldWanted
