/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Interval.Set.OrdConnected
public import MathlibExt.Analysis.Calculus.HigherPartials

/-!
# Irrotational free-boundary Euler water waves

## i. Overview

The classical velocity-potential formulation uses a harmonic bulk potential, a fixed-bed
or deep-water condition, and two equations evaluated on the moving graph of the elevation.
The Bernoulli equation uses the time derivative at a *fixed spatial point*, evaluated afterwards
at the surface. It does not differentiate the moving surface trace of the potential.

## ii. Main definitions

- `FluidDynamics.IrrotationalWaterWaves.fluidDomain`: the strict subgraph of the elevation inside
  the container `O`; it is open when `O` is open and the elevation is continuous.
- `FluidDynamics.IrrotationalWaterWaves.IsSolution`: the classical system in this domain.

## iii. References

- [A. C. L. Ashton and A. S. Fokas, *A Nonlocal Formulation of Rotational Water Waves*
  (§1.1, (1.3a)–(1.4b))][ashtonFokas2009waterwaves].
- [T. de Poyferré and Q.-H. Nguyen, *A paradifferential reduction for the gravity-capillary waves
  system at low regularity and applications* (§1.1, (1.4)–(1.8))][dePoyferreNguyen2016waterwaves].
- [P. Trinh and J. Tweedy, *Fluid Dynamics* (University of Bath, 2026),
  Governing equations of water waves
  (far-field condition after (5.1.6))][trinhWaterwavesEquations].
-/

@[expose] public section

namespace FluidDynamics.IrrotationalWaterWaves

open Filter MetaMathlibExt Set
open scoped BigOperators Topology

/-- Spatial coordinates with `d` horizontal coordinates followed by the vertical coordinate.

Source: [A. C. L. Ashton and A. S. Fokas, *A Nonlocal Formulation of Rotational Water Waves*
(§1, (1.1)–(1.2))][ashtonFokas2009waterwaves]. -/
abbrev Point (d : ℕ) := (Fin d → ℝ) × ℝ

/-- The portion of the fixed container `O` strictly below the graph of `η`.

Source: [T. de Poyferré and Q.-H. Nguyen, *A paradifferential reduction for the gravity-capillary
waves system at low regularity and applications* (§1.1, (1.4))][dePoyferreNguyen2016waterwaves]. -/
def fluidDomain {d : ℕ} (O : Set (Point d)) (η : (Fin d → ℝ) → ℝ) : Set (Point d) :=
  {p ∈ O | p.2 < η p.1}

/-- The bottom condition is either impermeability on a fixed bed, or velocity tending to zero
at infinite depth in a fluid at rest far below the surface.

Source: [P. Trinh and J. Tweedy, *Fluid Dynamics* (University of Bath, 2026),
  Governing equations of water waves
(far-field and finite-channel conditions after (5.1.6))][trinhWaterwavesEquations]. -/
inductive Bottom where
  /-- A fixed impermeable bed. -/
  | impermeable
  /-- No bed; the velocity tends to zero as height tends to minus infinity. -/
  | infiniteDepth

variable {d : ℕ}

/-- The vector of derivatives in the horizontal coordinates.

Source: [A. C. L. Ashton and A. S. Fokas, *A Nonlocal Formulation of Rotational Water Waves*
(§1.1, (1.4a))][ashtonFokas2009waterwaves]. -/
noncomputable def horizontalGradient (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i => partialDeriv f i x

/-- The spatial gradient: the horizontal coordinate derivatives and the vertical derivative.

Source: [A. C. L. Ashton and A. S. Fokas, *A Nonlocal Formulation of Rotational Water Waves*
(§1.1, (1.3)–(1.4a))][ashtonFokas2009waterwaves]. -/
noncomputable def gradient (φ : Point d → ℝ) (p : Point d) : Point d :=
  (horizontalGradient (fun x => φ (x, p.2)) p.1, deriv (fun y => φ (p.1, y)) p.2)

/-- The Euclidean dot product, including the vertical coordinate. In particular `dot v v` is the
squared Euclidean speed, not the square of the product-space maximum norm.

Source: [A. C. L. Ashton and A. S. Fokas, *A Nonlocal Formulation of Rotational Water Waves*
(§1.1, (1.3b)–(1.3d))][ashtonFokas2009waterwaves]. -/
def dot (p q : Point d) : ℝ := (p.1 ⬝ᵥ q.1) + p.2 * q.2

/-- The spatial Laplacian, the sum of the pure second derivatives in all spatial coordinates.

Source: [A. C. L. Ashton and A. S. Fokas, *A Nonlocal Formulation of Rotational Water Waves*
(§1.1, (1.3a))][ashtonFokas2009waterwaves]. -/
noncomputable def laplacian (φ : Point d → ℝ) (p : Point d) : ℝ :=
  (∑ i, partialDeriv (partialDeriv (fun x => φ (x, p.2)) i) i p.1) +
    deriv (deriv (fun y => φ (p.1, y))) p.2

/-- The capillary term before multiplication by the surface tension divided by density:
`div (∇η / sqrt (1 + |∇η|²))`. This is the negative of the signed mean curvature `H` in
de Poyferré and Nguyen's convention.

Source: [T. de Poyferré and Q.-H. Nguyen, *A paradifferential reduction for the gravity-capillary
waves system at low regularity and applications*
(§1.1, after (1.7))][dePoyferreNguyen2016waterwaves]. -/
noncomputable def capillaryDivergence (η : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ i, partialDeriv (fun z =>
    let ξ := horizontalGradient η z
    ξ i / Real.sqrt (1 + ξ ⬝ᵥ ξ)) i x

/-- The wetted fixed bed: boundary points of the container strictly below the free surface.

Source: [T. de Poyferré and Q.-H. Nguyen, *A paradifferential reduction for the gravity-capillary
waves system at low regularity and applications*
(§1.1, fixed bottom before (1.4))][dePoyferreNguyen2016waterwaves]. -/
def wetBed (O : Set (Point d)) (η : (Fin d → ℝ) → ℝ) : Set (Point d) :=
  {p ∈ frontier O | p.2 < η p.1}

/-- Zero normal flow at `p`, with the outward normal represented by a nonzero gradient of a
local defining function `b` that vanishes at `p` and is negative in `O` near `p`. Normalization
is immaterial because the velocity's dot product with this normal must be zero.

Source: [A. C. L. Ashton and A. S. Fokas, *A Nonlocal Formulation of Rotational Water Waves*
(§1.1, (1.3b), expressed using a local defining function)][ashtonFokas2009waterwaves]. -/
def NoNormalFlow (O : Set (Point d)) (φ : Point d → ℝ) (p : Point d) : Prop :=
  ∃ U : Set (Point d), IsOpen U ∧ p ∈ U ∧
    ∃ b : Point d → ℝ, DifferentiableAt ℝ b p ∧ b p = 0 ∧
      (∀ q ∈ U, q ∈ O ↔ b q < 0) ∧ gradient b p ≠ 0 ∧ dot (gradient φ p) (gradient b p) = 0

/-- **Irrotational free-boundary Euler water-wave system.** The horizontal dimension is positive,
`I` is a time interval, and `g > 0` and `σ ≥ 0` are gravity and surface tension divided by the
constant fluid density, respectively. The fixed open connected container `O` contains a uniform
strip up to the free surface `y = η t x` for all times in `I`. The potential `φ` and elevation
`η` are represented by ambient functions. The potential must be jointly differentiable in
space and time at each free-surface point, so the two separate derivatives in Bernoulli's
condition are components of one differential. The other regularity fields require the
indicated classical derivatives, with second derivatives of `η` only for positive tension.

The potential is harmonic below the surface. For an impermeable bed, at each time in `I` at least
one point of `frontier O` lies below the free surface; at every such point the potential is
differentiable and its normal derivative vanishes. The normal can be any nonzero gradient of a
local defining function that is negative in `O`; no unit normalization is needed. For infinite
depth, `O` is all space and the velocity `∇φ` tends to zero as the vertical coordinate goes to
minus infinity at each fixed horizontal position and time.
On the surface the time derivative of `η` is the vertical velocity minus the dot product of
the horizontal elevation slope and horizontal velocity. The Eulerian time derivative of `φ`
plus half the squared Euclidean speed, plus `g * η`, minus `σ` times the capillary divergence,
is zero there. This last equation fixes the time-dependent additive gauge of the potential.

Source: [A. C. L. Ashton and A. S. Fokas, *A Nonlocal Formulation of Rotational Water Waves*
(§1.1, (1.3a)–(1.4b))][ashtonFokas2009waterwaves];
[T. de Poyferré and Q.-H. Nguyen, *A paradifferential reduction for the gravity-capillary waves
system at low regularity and applications* (§1.1, (1.4)–(1.8))][dePoyferreNguyen2016waterwaves];
[P. Trinh and J. Tweedy, *Fluid Dynamics* (University of Bath, 2026),
  Governing equations of water waves
(far-field condition after (5.1.6))][trinhWaterwavesEquations]. -/
structure IsSolution (bottom : Bottom) (I : Set ℝ) (O : Set (Point d)) (g σ : ℝ)
    (η : ℝ → (Fin d → ℝ) → ℝ) (φ : ℝ → Point d → ℝ) : Prop where
  positive_dimension : 0 < d
  time_interval : I.OrdConnected
  gravity_pos : 0 < g
  surface_tension_nonneg : 0 ≤ σ
  container_open : IsOpen O
  container_connected : IsConnected O
  uniform_strip : ∃ h : ℝ, 0 < h ∧
    ∀ t ∈ I, ∀ (x : Fin d → ℝ) (y : ℝ), η t x - h ≤ y → y ≤ η t x → (x, y) ∈ O
  elevation_differentiable : ∀ t ∈ I, ∀ x,
    DifferentiableAt ℝ (η t) x ∧ DifferentiableAt ℝ (fun τ => η τ x) t
  capillary_regular : 0 < σ → ∀ t ∈ I, ∀ x, ContDiffAt ℝ 2 (η t) x
  harmonic : ∀ t ∈ I, ∀ p ∈ fluidDomain O (η t),
    ContDiffAt ℝ 2 (φ t) p ∧ laplacian (φ t) p = 0
  bottom_condition : match bottom with
    | .impermeable => ∀ t ∈ I, (wetBed O (η t)).Nonempty ∧
        ∀ p ∈ wetBed O (η t), DifferentiableAt ℝ (φ t) p ∧ NoNormalFlow O (φ t) p
    | .infiniteDepth => O = univ ∧ ∀ t ∈ I, ∀ x,
        Tendsto (fun y => gradient (φ t) (x, y)) atBot (𝓝 0)
  surface_differentiable : ∀ t ∈ I, ∀ x,
    DifferentiableAt ℝ (fun q : ℝ × Point d => φ q.1 q.2) (t, (x, η t x))
  kinematic : ∀ t ∈ I, ∀ x,
    let v := gradient (φ t) (x, η t x)
    deriv (fun τ => η τ x) t = v.2 - (horizontalGradient (η t) x ⬝ᵥ v.1)
  bernoulli : ∀ t ∈ I, ∀ x,
    let p := (x, η t x)
    let v := gradient (φ t) p
    deriv (fun τ => φ τ p) t + dot v v / 2 + g * η t x - σ * capillaryDivergence (η t) x = 0

end FluidDynamics.IrrotationalWaterWaves
