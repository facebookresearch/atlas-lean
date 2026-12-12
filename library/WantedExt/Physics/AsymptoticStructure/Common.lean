/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import PhyslibExt.FluidDynamics.DAlembertSphere
public import PhyslibExt.Relativity.KaluzaKleinDefs
public import PhyslibExt.Relativity.KerrMetric

/-! # Shared concrete objects for asymptotic structure and gravitational lensing

Coordinate conventions. Points of a four-dimensional coordinate patch are `x : Fin 4 → ℝ`; for
Bondi–Sachs coordinates `x = (u, r, θ, φ)`. A metric in coordinates is
`g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ`, and its curvature is computed with
`coordChristoffel` and `coordRiemann` from `PhyslibExt.Relativity.KerrMetric`
(`Rⁱⱼₖₗ = ∂ₖ Γⁱₗⱼ - ∂ₗ Γⁱₖⱼ + Γⁱₖₘ Γᵐₗⱼ - Γⁱₗₘ Γᵐₖⱼ`). Angular coordinates on the unit sphere
are `y = (θ, φ) : Fin 2 → ℝ` with `θ ∈ (0, π)`. Smoothness of a field on the whole sphere, the
poles included, is expressed by a smooth extension to the ambient `ℝ³` of the point
`n(θ, φ) = (sin θ cos φ, sin θ sin φ, cos θ)`.

For thin gravitational lenses, angles live in `EuclideanSpace ℝ (Fin 2)` with its Lebesgue
measure, and second derivatives are `D²ψ θ (eᵢ, eⱼ)` with `eᵢ = EuclideanSpace.single i 1`.
-/

open Set Filter Topology Asymptotics Matrix MeasureTheory
open scoped ContDiff

namespace WantedExt.Physics.AsymptoticStructure

open Real

@[expose] public section

/-- The round metric of the unit sphere in coordinates `(θ, φ)`:
`q = dθ² + sin² θ dφ²`, that is `q = !![1, 0; 0, sin² θ]`. -/
noncomputable def asRoundMetric (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0; 0, sin θ ^ 2]

/-- The round metric as a metric in coordinates `y = (θ, φ)` on `ℝ²`: `y ↦ asRoundMetric (y 0)`,
the form needed to apply `coordChristoffel` to the sphere. -/
noncomputable def asSphereCoordMetric (y : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  asRoundMetric (y 0)

/-- The unit vector `n(θ, φ) = (sin θ cos φ, sin θ sin φ, cos θ) ∈ S² ⊆ ℝ³`: the coordinates of
the radial unit vector of spherical coordinates. -/
noncomputable abbrev asSpherePoint (θ φ : ℝ) : Fin 3 → ℝ :=
  ⇑(FluidDynamics.SpherePotentialFlow.radialUnit θ φ)

/-- The coordinate frame of the sphere in `ℝ³`: `asSphereFrame θ φ 0 = ∂_θ n =
(cos θ cos φ, cos θ sin φ, -sin θ)` and `asSphereFrame θ φ 1 = ∂_φ n = (-sin θ sin φ,
sin θ cos φ, 0)`. -/
noncomputable def asSphereFrame (θ φ : ℝ) : Fin 2 → Fin 3 → ℝ :=
  ![![cos θ * cos φ, cos θ * sin φ, -sin θ], ![-(sin θ * sin φ), sin θ * cos φ, 0]]

/-- The future null vector `n^a = (1, sin θ cos φ, sin θ sin φ, cos θ)` of the direction
`(θ, φ)`, used to define the Bondi four-momentum. -/
noncomputable def asNullNormal (θ φ : ℝ) : Fin 4 → ℝ :=
  ![1, sin θ * cos φ, sin θ * sin φ, cos θ]

/-- The integral over the unit sphere against the area element `dΩ = sin θ dθ dφ`:
`∮ f dΩ = ∫₀^π ∫₀^{2π} f(θ, φ) sin θ dφ dθ`. -/
noncomputable def asSphereIntegral (f : ℝ → ℝ → ℝ) : ℝ :=
  ∫ θ in (0)..π, ∫ φ in (0)..(2 * π), f θ φ * sin θ

/-- A family `f u (θ, φ)` of functions on the sphere, depending on a real parameter `u`, is
jointly smooth on `ℝ × S²`, poles included: some `C^∞` function `F` on `ℝ × ℝ³` satisfies
`F (u, n(θ, φ)) = f u θ φ` for all `u`, `φ` and `θ ∈ (0, π)`. -/
def asIsSmoothSphereScalar (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ F : ℝ × (Fin 3 → ℝ) → ℝ, ContDiff ℝ ∞ F ∧
    ∀ u θ φ : ℝ, θ ∈ Ioo 0 π → F (u, asSpherePoint θ φ) = f u θ φ

/-- A family of covariant two-tensors `T u (θ, φ)` on the sphere, given by coordinate components
`T_AB`, is jointly smooth on `ℝ × S²`, poles included: there are `C^∞` functions `F_ij` on
`ℝ × ℝ³` with `T_AB = ∑ᵢⱼ (∂_A n)ⁱ F_ij(u, n) (∂_B n)ʲ` for all `u`, `φ` and `θ ∈ (0, π)`. -/
def asIsSmoothSphereTensor (T : ℝ → ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∃ F : ℝ × (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ, (∀ i j, ContDiff ℝ ∞ (fun p => F p i j)) ∧
    ∀ u θ φ : ℝ, θ ∈ Ioo 0 π → ∀ A B : Fin 2,
      T u θ φ A B = ∑ i, ∑ j,
        asSphereFrame θ φ A i * F (u, asSpherePoint θ φ) i j * asSphereFrame θ φ B j

/-- Raising both indices with the round metric: `T^{AB} = q^{AC} T_CD q^{DB}`, that is
`q⁻¹ T q⁻¹`. -/
noncomputable def asRaise (θ : ℝ) (T : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (asRoundMetric θ)⁻¹ * T * (asRoundMetric θ)⁻¹

/-- The full contraction `T_AB T^AB = ∑_{A,B} T^{AB} T_AB` with indices raised by `q`. -/
noncomputable def asSphereNormSq (θ : ℝ) (T : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ∑ A, ∑ B, asRaise θ T A B * T A B

/-- The double divergence `D_A D_B T^{AB}` on the round sphere of a contravariant two-tensor
field `T^{AB}(y)`: with `Γ` the Christoffel symbols of `q`,
`W^A = ∂_B T^{AB} + Γ^A_{BC} T^{CB} + Γ^B_{BC} T^{AC}` and `D_A W^A = ∂_A W^A + Γ^A_{AC} W^C`. -/
noncomputable def asSphereDoubleDiv (T : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (y : Fin 2 → ℝ) : ℝ :=
  let Γ := coordChristoffel asSphereCoordMetric
  let W : (Fin 2 → ℝ) → Fin 2 → ℝ := fun z A =>
    ∑ B, fderiv ℝ (fun w => T w A B) z (Pi.single B 1) +
      ∑ B, ∑ C, (Γ z A B C * T z C B + Γ z B B C * T z A C)
  ∑ A, fderiv ℝ (fun w => W w A) y (Pi.single A 1) + ∑ A, ∑ C, Γ y A A C * W y C

/-- The covariant Hessian on the round sphere: `D_A D_B f = ∂_A ∂_B f - Γ^C_{AB} ∂_C f`. -/
noncomputable def asSphereHessian (f : (Fin 2 → ℝ) → ℝ) (y : Fin 2 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun A B =>
    fderiv ℝ (fun z => fderiv ℝ f z (Pi.single B 1)) y (Pi.single A 1) -
      ∑ C, coordChristoffel asSphereCoordMetric y C A B * fderiv ℝ f y (Pi.single C 1)

/-- The Laplacian of the round sphere: `D² f = q^{AB} D_A D_B f`. -/
noncomputable def asSphereLaplacian (f : (Fin 2 → ℝ) → ℝ) (y : Fin 2 → ℝ) : ℝ :=
  ∑ A, ∑ B, (asSphereCoordMetric y)⁻¹ A B * asSphereHessian f y A B

/-- The magnetic (curl) part `ε^{AB} D_A D^C T_{CB}` of a covariant two-tensor field `T_AB(y)` on
the round sphere, with `ε^{θφ} = -ε^{φθ} = 1 / sin θ`,
`D_D T_{CB} = ∂_D T_{CB} - Γ^E_{DC} T_{EB} - Γ^E_{DB} T_{CE}` and `W_B = q^{CD} D_D T_{CB}`;
since `Γ` is symmetric, `ε^{AB} D_A W_B = ε^{AB} ∂_A W_B`. -/
noncomputable def asSphereCurlDiv (T : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (y : Fin 2 → ℝ) : ℝ :=
  let Γ := coordChristoffel asSphereCoordMetric
  let W : (Fin 2 → ℝ) → Fin 2 → ℝ := fun z B =>
    ∑ C, ∑ D, (asSphereCoordMetric z)⁻¹ C D *
      (fderiv ℝ (fun w => T w C B) z (Pi.single D 1) -
        ∑ E, (Γ z E D C * T z E B + Γ z E D B * T z C E))
  let ε : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1 / sin (y 0); -(1 / sin (y 0)), 0]
  ∑ A, ∑ B, ε A B * fderiv ℝ (fun z => W z B) y (Pi.single A 1)

/-- The Ricci tensor of a metric in coordinates: `R_{jl} = Rⁱ_{jil}`, which is
`KaluzaKlein.ricci`. -/
noncomputable abbrev asCoordRicci {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (j l : Fin n) : ℝ :=
  KaluzaKlein.ricci g x j l

/-- The scalar curvature of a metric in coordinates: `R = g^{jl} R_{jl}`, which is
`KaluzaKlein.scalar`. -/
noncomputable abbrev asCoordScalar {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) : ℝ :=
  KaluzaKlein.scalar g x

/-- The Riemann tensor with all indices down: `R_{abcd} = g_{ai} Rⁱ_{bcd}`. -/
noncomputable def asCoordRiemannLow {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (a b c d : Fin n) : ℝ :=
  ∑ i, g x a i * coordRiemann g x i b c d

/-- The Weyl tensor of a four-dimensional metric in coordinates:
`C_{abcd} = R_{abcd} - (g_{a[c} R_{d]b} - g_{b[c} R_{d]a}) + (1/3) R g_{a[c} g_{d]b}`, where
`T_{[cd]} = (T_{cd} - T_{dc}) / 2`. -/
noncomputable def asCoordWeyl (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ)
    (a b c d : Fin 4) : ℝ :=
  let G := g x
  let Ric := asCoordRicci g x
  asCoordRiemannLow g x a b c d -
    ((G a c * Ric d b - G a d * Ric c b) / 2 - (G b c * Ric d a - G b d * Ric c a) / 2) +
    asCoordScalar g x / 3 * ((G a c * G d b - G a d * G c b) / 2)

/-- The contraction of a real four-index tensor with four complex vectors:
`W(v₁, v₂, v₃, v₄) = ∑ W_{abcd} v₁^a v₂^b v₃^c v₄^d`, used for the Newman–Penrose Weyl scalars. -/
noncomputable def asContract4 (W : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (v₁ v₂ v₃ v₄ : Fin 4 → ℂ) : ℂ :=
  ∑ a, ∑ b, ∑ c, ∑ d, (W a b c d : ℂ) * v₁ a * v₂ b * v₃ c * v₄ d

/-- The Bondi–Sachs metric in coordinates `x = (u, r, θ, φ)`, with `r = x 1`:
`ds² = -(V/r) e^{2β} du² - 2 e^{2β} du dr + r² h_AB (dx^A - U^A du)(dx^B - U^B du)`.
Its components are `g_uu = -(V/r) e^{2β} + r² h_AB U^A U^B`, `g_ur = -e^{2β}`,
`g_uA = -r² h_AB U^B`, `g_rr = g_rA = 0` and `g_AB = r² h_AB`. -/
noncomputable def asBondiSachsMetric (V β : (Fin 4 → ℝ) → ℝ) (U : (Fin 4 → ℝ) → Fin 2 → ℝ)
    (h : (Fin 4 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let r := x 1
  let e := exp (2 * β x)
  let hU : Fin 2 → ℝ := fun A => ∑ B, h x A B * U x B
  let UhU := ∑ A, U x A * hU A
  !![-(V x / r) * e + r ^ 2 * UhU, -e, -(r ^ 2 * hU 0), -(r ^ 2 * hU 1);
     -e, 0, 0, 0;
     -(r ^ 2 * hU 0), 0, r ^ 2 * h x 0 0, r ^ 2 * h x 0 1;
     -(r ^ 2 * hU 1), 0, r ^ 2 * h x 1 0, r ^ 2 * h x 1 1]

/-- The exterior Bondi region `{x = (u, r, θ, φ) | r > R, θ ∈ (0, π)}`. -/
def asBondiRegion (R : ℝ) : Set (Fin 4 → ℝ) :=
  {x | R < x 1 ∧ x 2 ∈ Ioo 0 π}

/-- The compactifying coordinate change `(u, r, θ, φ) ↦ (u, 1/r, θ, φ)`. -/
noncomputable def asInvRadius (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![x 0, (x 1)⁻¹, x 2, x 3]

/-- The compactified region `{y = (u, ρ, θ, φ) | ρ < 1/R, θ ∈ (0, π)}`, for `R > 0` an open set
containing the boundary `ρ = 0` (null infinity) and the image `0 < ρ < 1/R` of `asBondiRegion R`. -/
noncomputable def asCompactRegion (R : ℝ) : Set (Fin 4 → ℝ) :=
  {y | y 1 < R⁻¹ ∧ y 2 ∈ Ioo 0 π}

/-- Smooth null infinity for Bondi–Sachs data: the functions `h_AB`, `β`, `U^A` and `V/r` are
smooth functions of `(u, ρ = 1/r, θ, φ)` up to and across `ρ = 0`. Explicitly, there are
functions `hc`, `βc`, `Uc`, `Wc`, each `C^∞` on `asCompactRegion R`, with
`h x = hc (asInvRadius x)`, `β x = βc (asInvRadius x)`, `U x = Uc (asInvRadius x)` and
`V x / r = Wc (asInvRadius x)` on `asBondiRegion R`. -/
def asSmoothAtNullInfinity (R : ℝ) (V β : (Fin 4 → ℝ) → ℝ) (U : (Fin 4 → ℝ) → Fin 2 → ℝ)
    (h : (Fin 4 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∃ (hc : (Fin 4 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (βc Wc : (Fin 4 → ℝ) → ℝ)
    (Uc : (Fin 4 → ℝ) → Fin 2 → ℝ),
    (∀ A B, ContDiffOn ℝ ∞ (fun y => hc y A B) (asCompactRegion R)) ∧
    ContDiffOn ℝ ∞ βc (asCompactRegion R) ∧ ContDiffOn ℝ ∞ Wc (asCompactRegion R) ∧
    (∀ A, ContDiffOn ℝ ∞ (fun y => Uc y A) (asCompactRegion R)) ∧
    ∀ x ∈ asBondiRegion R, h x = hc (asInvRadius x) ∧ β x = βc (asInvRadius x) ∧
      U x = Uc (asInvRadius x) ∧ V x / x 1 = Wc (asInvRadius x)

/-- The Bondi fall-off conditions as `r → ∞` at fixed `(u, θ, φ)`, `θ ∈ (0, π)`:
`h_AB = q_AB + C_AB / r + O(r⁻²)`, `β = O(r⁻²)`, `U^A = O(r⁻²)` and
`V / r = 1 - 2M / r + O(r⁻²)`, where `C_AB(u, θ, φ)` is the shear and `M(u, θ, φ)` the mass
aspect. -/
def asBondiFalloff (V β : (Fin 4 → ℝ) → ℝ) (U : (Fin 4 → ℝ) → Fin 2 → ℝ)
    (h : (Fin 4 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (C : ℝ → ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (M : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ u θ φ : ℝ, θ ∈ Ioo 0 π →
    (∀ A B, (fun r : ℝ => h ![u, r, θ, φ] A B - asRoundMetric θ A B - C u θ φ A B / r)
      =O[atTop] (fun r : ℝ => (r ^ 2)⁻¹)) ∧
    (fun r : ℝ => β ![u, r, θ, φ]) =O[atTop] (fun r : ℝ => (r ^ 2)⁻¹) ∧
    (∀ A, (fun r : ℝ => U ![u, r, θ, φ] A) =O[atTop] (fun r : ℝ => (r ^ 2)⁻¹)) ∧
    (fun r : ℝ => V ![u, r, θ, φ] / r - (1 - 2 * M u θ φ / r)) =O[atTop]
      (fun r : ℝ => (r ^ 2)⁻¹)

/-- The Bondi news tensor `N_AB = ∂_u C_AB`. -/
noncomputable def asNews (C : ℝ → ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ) (u θ φ : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun A B => deriv (fun v => C v θ φ A B) u

/-- The Bondi mass of the cut `{u} × S²`: `m_B(u) = (1 / 4π) ∮ M(u, ·) dΩ`. -/
noncomputable def asBondiMass (M : ℝ → ℝ → ℝ → ℝ) (u : ℝ) : ℝ :=
  (4 * π)⁻¹ * asSphereIntegral (M u)

/-- The Bondi four-momentum `P^a(u) = (1 / 4π) ∮ M(u, ·) n^a dΩ` with
`n^a = (1, sin θ cos φ, sin θ sin φ, cos θ)`; `P^0 = m_B`. -/
noncomputable def asBondiMomentum (M : ℝ → ℝ → ℝ → ℝ) (u : ℝ) (a : Fin 4) : ℝ :=
  (4 * π)⁻¹ * asSphereIntegral (fun θ φ => M u θ φ * asNullNormal θ φ a)

/-- The Gram matrix of a normalized null tetrad `(l, n, e₂, e₃)` in signature `(-, +, +, +)`:
`g(l, n) = -1`, `g(e₂, e₂) = g(e₃, e₃) = 1`, all other products `0`; with
`m = (e₂ + i e₃)/√2` this is `l·n = -1`, `m·m̄ = 1`. -/
def asNullTetradGram : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -1, 0, 0; -1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

/-- The five Newman–Penrose Weyl scalars of a Weyl tensor `W` in the tetrad `(l, n, e₂, e₃)`,
with `m = (e₂ + i e₃)/√2`: `Ψ₀ = W(l, m, l, m)`, `Ψ₁ = W(l, n, l, m)`, `Ψ₂ = W(l, m, m̄, n)`,
`Ψ₃ = W(l, n, m̄, n)`, `Ψ₄ = W(n, m̄, n, m̄)`. -/
noncomputable def asWeylScalars (W : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (e : Fin 4 → Fin 4 → ℝ) : Fin 5 → ℂ :=
  let l : Fin 4 → ℂ := fun a => (e 0 a : ℂ)
  let n : Fin 4 → ℂ := fun a => (e 1 a : ℂ)
  let m : Fin 4 → ℂ := fun a => ((e 2 a : ℂ) + Complex.I * (e 3 a : ℂ)) / (√2 : ℂ)
  let mb : Fin 4 → ℂ := fun a => ((e 2 a : ℂ) - Complex.I * (e 3 a : ℂ)) / (√2 : ℂ)
  ![asContract4 W l m l m, asContract4 W l n l m, asContract4 W l m mb n,
    asContract4 W l n mb n, asContract4 W n mb n mb]

/-- A matrix `G` has Lorentzian signature `(-, +, +, +)`: some invertible `P` has
`Pᵀ G P = diag(-1, 1, 1, 1)`. -/
def asIsLorentzianMatrix (G : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∃ P : Matrix (Fin 4) (Fin 4) ℝ, IsUnit P ∧ Pᵀ * G * P = diagonal ![-1, 1, 1, 1]

end

end WantedExt.Physics.AsymptoticStructure

namespace WantedExt.Physics.GravitationalLensing

open Real

@[expose] public section

/-- The second partial derivatives `ψᵢⱼ(θ) = D²ψ(θ)(eᵢ, eⱼ)` of a lens potential `ψ`, for the
standard basis `eᵢ` of the lens plane `ℝ²`. -/
noncomputable def glHessEntry (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (θ : EuclideanSpace ℝ (Fin 2))
    (i j : Fin 2) : ℝ :=
  fderiv ℝ (fderiv ℝ ψ) θ
    (EuclideanSpace.basisFun (Fin 2) ℝ i) (EuclideanSpace.basisFun (Fin 2) ℝ j)

/-- The thin-lens map `η(θ) = θ - ∇ψ(θ)` from image positions to source positions. -/
noncomputable def glLensMap (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  θ - gradient ψ θ

/-- The Fermat potential (time-delay function) `T_β(θ) = |θ - β|² / 2 - ψ(θ)`. -/
noncomputable def glFermatPotential (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (β θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖θ - β‖ ^ 2 / 2 - ψ θ

/-- The Jacobian matrix of the lens map, `A(θ) = I - Hess ψ(θ)`, with entries
`Aᵢⱼ = δᵢⱼ - ψᵢⱼ`. -/
noncomputable def glLensJacobian (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - glHessEntry ψ θ i j

/-- The convergence `κ = (ψ₁₁ + ψ₂₂) / 2 = ∇²ψ / 2` (coordinates `0, 1` play the roles of
`1, 2`). -/
noncomputable def glConvergence (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (glHessEntry ψ θ 0 0 + glHessEntry ψ θ 1 1) / 2

/-- The first shear component `γ₁ = (ψ₁₁ - ψ₂₂) / 2`. -/
noncomputable def glShear1 (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    ℝ :=
  (glHessEntry ψ θ 0 0 - glHessEntry ψ θ 1 1) / 2

/-- The second shear component `γ₂ = ψ₁₂`. -/
noncomputable def glShear2 (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    ℝ :=
  glHessEntry ψ θ 0 1

/-- The shear modulus `|γ| = √(γ₁² + γ₂²)`. -/
noncomputable def glShearNorm (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  √(glShear1 ψ θ ^ 2 + glShear2 ψ θ ^ 2)

/-- The signed magnification `μ(θ) = 1 / det A(θ)` (Lean's `1 / 0 = 0` on critical curves). -/
noncomputable def glMagnification (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 / (glLensJacobian ψ θ).det

/-- The images of a source at `β`: the solutions `θ` of the lens equation `η(θ) = β`. -/
def glImages (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (β : EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {θ | glLensMap ψ θ = β}

/-- The deflection angle of a convergence `κ`:
`α(θ) = (1/π) ∫_{ℝ²} κ(θ') (θ - θ') / |θ - θ'|² d²θ'`. -/
noncomputable def glDeflection (κ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (1 / π) • ∫ θ', (κ θ' * (‖θ - θ'‖ ^ 2)⁻¹) • (θ - θ')

end

end WantedExt.Physics.GravitationalLensing
