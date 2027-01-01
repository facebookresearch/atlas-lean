/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.CylinderSobolev
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# A two-population free-boundary model of cell mechanics

In one space dimension, cells of a population `A` (proliferating, in `(s₀, s₁(t))`) and of a
population `B` (non-proliferating, in `(s₁(t), s₂(t))`) interact through nearest-neighbour forces
`F_A, F_B` of the inter-cell distance and move with the drag coefficients `η_A, η_B`. The
continuum limit of the individual-based model is the free-boundary problem

`∂ₜρ_A = ∂ₓ(D_A(ρ_A) ∂ₓρ_A) + G(ρ_A) ρ_A` in `(s₀, s₁(t))`,
`∂ₜρ_B = ∂ₓ(D_B(ρ_B) ∂ₓρ_B)` in `(s₁(t), s₂(t))`,

with `D_l(ρ) = -F_l'(1/ρ) / (η_l ρ²)`, the boundary and transmission conditions (3.1) and the
equations (3.2) of the free boundaries, `ṡ₁ = -∂ₓF_A(1/ρ_A) / (η_A ρ_A)` at `s₁` and
`ṡ₂ = (2 / η_B) F_B(1/ρ_B)` at `s₂`.

## Main definitions

* `Params`: the parameters of the model.
* `diffusion`, `Assumptions`: the diffusion coefficient `D_l` and the corrected force and growth
  hypotheses described below.
* `InitialData`, `IsSolution`: the initial data with compatibility at time zero and a solution
  of the free-boundary problem with the diffusion terms in expanded form.
* `IsTravelingWave`: a travelling-wave solution of the problem on the line.

## Modelling choices

* The forces `F_l` are functions of the inter-cell distance `r = 1 / ρ`; the source writes the
  conditions on `F_l` in terms of `F_l(1/ρ)` and states smoothness on `(ρ_l^eq, ∞)`, so the
  smoothness of `ρ ↦ F_l(1/ρ)` is required there.
* The Sobolev regularity `ρ_l ∈ H¹(0, T; L²(Ω_l(t))) ∩ L²(0, T; H²(Ω_l(t)))` on the moving
  domains is expressed as the existence of the weak derivatives `∂ₜρ_l, ∂ₓρ_l, ∂ₓ²ρ_l` in `L²` of
  the space-time domain `{(t, x) : 0 < t < T, x ∈ Ω_l(t)}`; the boundary conditions are required
  for almost every `t` for a `C¹` representative of `x ↦ ρ_l(t, x)` on the closed interval.
* The initial condition `ρ_l(0, ·) = ρ_l⁰` holds in `L²`; the initial data are `C³` on the closed
  interval, satisfy `ρ_l⁰ ≥ ρ_l^eq` and the boundary and transmission conditions (3.1) at `t = 0`.
* The conditions (3.1) and (3.2) contain the derivatives of `x ↦ F_l(1/ρ_l)` at the ends of the
  intervals. Their existence is required there: where a density equals `ρ_l^eq`, the regularity of
  `ρ_l` and the right continuity of `ρ ↦ F_l(1/ρ)` do not give it.

## Corrections of the source

* The condition `F_l ∈ H¹(0, ∞)` of Assumption 3.1 (i) is dropped: it contradicts the lower bound
  `D_l ≥ d_l > 0` on `(ρ_l^eq, ∞)` and neither proof uses it. Of its consequences, the continuity
  of `ρ ↦ F_l(1/ρ)` at `ρ_l^eq` from the right is required.
* `F_l'(1/ρ) = 0` is required for `ρ < ρ_l^eq` only: a derivative has no jump discontinuity, so it
  cannot vanish at `ρ_l^eq` while `D_l ≥ d_l > 0` above it.
* The sign condition on `G'` is on the open interval `(0, ρ^M)`, as the page states.

## References

* T. Lorenzi, P. J. Murray and M. Ptashnyk, *From individual-based mechanical models of
  multicellular systems to free-boundary problems*, Interfaces and Free Boundaries 22 (2020),
  205–244, <https://doi.org/10.4171/ifb/439>; preprint arXiv:1903.06590v2 (January 2020, before
  publication), whose numbering is used: Section 2, Assumption 3.1, Definition 3.2, Theorem 3.3 and
  Theorem 4.1.
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.TwoPopulationFreeBoundary

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
open MathlibExt.Analysis.PDE.CylinderSobolev (IsWeakDerivOn)
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

/-- The **parameters** of the model: the left end `s₀` of the domain of population `A`, the drag
coefficients `η_A, η_B > 0`, the equilibrium densities `ρ_A^eq, ρ_B^eq > 0` (the densities below
which the intercellular forces vanish), the critical density `ρ^M > ρ_A^eq` above which the cells
of `A` stop dividing, the forces `F_A, F_B` as functions of the inter-cell distance, and the growth
rate `G` as a function of the density of `A`.

Source: Lorenzi–Murray–Ptashnyk (2020), Section 2. -/
structure Params where
  /-- The left end of the domain of population `A`. -/
  s0 : ℝ
  /-- The drag coefficient of population `A`. -/
  ηA : ℝ
  /-- The drag coefficient of population `B`. -/
  ηB : ℝ
  /-- The equilibrium density of population `A`. -/
  ρeqA : ℝ
  /-- The equilibrium density of population `B`. -/
  ρeqB : ℝ
  /-- The density above which the cells of `A` stop dividing. -/
  ρM : ℝ
  /-- The force of population `A` as a function of the inter-cell distance. -/
  FA : ℝ → ℝ
  /-- The force of population `B` as a function of the inter-cell distance. -/
  FB : ℝ → ℝ
  /-- The growth rate. -/
  G : ℝ → ℝ
  /-- The drag coefficient of `A` is positive. -/
  ηA_pos : 0 < ηA
  /-- The drag coefficient of `B` is positive. -/
  ηB_pos : 0 < ηB
  /-- The equilibrium density of `A` is positive. -/
  ρeqA_pos : 0 < ρeqA
  /-- The equilibrium density of `B` is positive. -/
  ρeqB_pos : 0 < ρeqB
  /-- The critical density exceeds the equilibrium density of `A`. -/
  ρeqA_lt_ρM : ρeqA < ρM

/-- The **nonlinear diffusion coefficient** `D(ρ) = -F'(1/ρ) / (η ρ²)` of a population with the
force `F` and the drag coefficient `η`.

Source: Lorenzi–Murray–Ptashnyk (2020), Eq. (2.20). -/
noncomputable def diffusion (η : ℝ) (F : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  -deriv F (1 / ρ) / (η * ρ ^ 2)

/-- `s ∈ W^{1,3}(0, T)`: `s` is continuous on `[0, T]`, in `L³` and has a weak derivative in
`L³` on `(0, T)`. -/
def MemW13 (T : ℝ) (s : ℝ → ℝ) : Prop :=
  ContinuousOn s (Icc 0 T) ∧ MemLp s 3 (volume.restrict (Ioo 0 T)) ∧
    ∃ g : ℝ → ℝ, MemLp g 3 (volume.restrict (Ioo 0 T)) ∧
      ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 T →
        ∫ t in Ioo 0 T, s t * deriv φ t = -∫ t in Ioo 0 T, g t * φ t

/-- The assumptions on the force `F`, the drag coefficient `η` and the equilibrium density `ρeq` of
a population: `ρ ↦ F(1/ρ)` is `C³` on `(ρeq, ∞)` and continuous from the right at `ρeq`;
`F(1/ρ) = 0` for `0 < ρ ≤ ρeq` and `F'(1/ρ) = 0` for `0 < ρ < ρeq`; `F(1/ρ) > 0` and `F'(1/ρ) < 0`
for `ρ > ρeq`; the diffusion coefficient is `C²` on `(ρeq, ∞)`, bounded on `(0, R)` for every `R`
and at least a constant `d > 0` on `(ρeq, ∞)`.

Source: Lorenzi–Murray–Ptashnyk (2020), Assumption 3.1 (i)–(ii) and Eq. (2.25), without the
condition `F ∈ H¹(0, ∞)` and with `F'(1/ρ) = 0` only for `ρ < ρeq` (see the corrections in the
module documentation). -/
structure ForceAssumptions (η : ℝ) (F : ℝ → ℝ) (ρeq : ℝ) : Prop where
  /-- `ρ ↦ F(1/ρ)` is `C³` on `(ρeq, ∞)`. -/
  smooth : ContDiffOn ℝ 3 (fun ρ => F (1 / ρ)) (Ioi ρeq)
  /-- `ρ ↦ F(1/ρ)` is continuous from the right at `ρeq`. -/
  continuous_right : ContinuousWithinAt (fun ρ => F (1 / ρ)) (Ici ρeq) ρeq
  /-- The force vanishes at densities up to the equilibrium density. -/
  force_zero : ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρeq → F (1 / ρ) = 0
  /-- The derivative of the force vanishes at densities below the equilibrium density. -/
  deriv_zero : ∀ ρ : ℝ, 0 < ρ → ρ < ρeq → deriv F (1 / ρ) = 0
  /-- The force is positive and decreasing in the distance above the equilibrium density. -/
  pos : ∀ ρ : ℝ, ρeq < ρ → 0 < F (1 / ρ) ∧ deriv F (1 / ρ) < 0
  /-- The diffusion coefficient is `C²` above the equilibrium density. -/
  diffusion_smooth : ContDiffOn ℝ 2 (diffusion η F) (Ioi ρeq)
  /-- The diffusion coefficient is bounded on `(0, R)`. -/
  diffusion_bdd : ∀ R : ℝ, ∃ C : ℝ, ∀ ρ ∈ Ioo 0 R, |diffusion η F ρ| ≤ C
  /-- The diffusion coefficient is bounded below above the equilibrium density. -/
  diffusion_pos : ∃ d : ℝ, 0 < d ∧ ∀ ρ : ℝ, ρeq < ρ → d ≤ diffusion η F ρ

/-- **Corrected force and growth assumptions.** The two `ForceAssumptions` omit global `H¹`
regularity of the forces and require `F_l'(1/ρ) = 0` only for `0 < ρ < ρ_l^eq`. The growth rate
`G ∈ C³(ℝ)` is positive on `(0, ρ^M)` and zero on `[ρ^M, ∞)`; strict negativity of `G'` is
required only on the open interval `(0, ρ^M)`.

Source: adapted from Lorenzi–Murray–Ptashnyk (2020), Assumption 3.1 (i)–(iii) and Eq. (2.28). -/
structure Assumptions (p : Params) : Prop where
  /-- The assumptions on the force of `A`. -/
  forceA : ForceAssumptions p.ηA p.FA p.ρeqA
  /-- The assumptions on the force of `B`. -/
  forceB : ForceAssumptions p.ηB p.FB p.ρeqB
  /-- The growth rate is `C³`. -/
  G_smooth : ContDiff ℝ 3 p.G
  /-- The growth rate is positive below the critical density. -/
  G_pos : ∀ ρ ∈ Ioo 0 p.ρM, 0 < p.G ρ
  /-- The growth rate vanishes from the critical density on. -/
  G_zero : ∀ ρ, p.ρM ≤ ρ → p.G ρ = 0
  /-- The growth rate is decreasing below the critical density. -/
  G_deriv_neg : ∀ ρ ∈ Ioo 0 p.ρM, deriv p.G ρ < 0

namespace Params

variable (p : Params)

/-- The diffusion coefficient of population `A`. -/
noncomputable def DA : ℝ → ℝ := diffusion p.ηA p.FA

/-- The diffusion coefficient of population `B`. -/
noncomputable def DB : ℝ → ℝ := diffusion p.ηB p.FB

end Params

/-- The function `(t, x) ↦ f t x` as a function on the plane `ℝ²` with the time first. -/
def spaceTime (f : ℝ → ℝ → ℝ) : E 2 → ℝ := fun q => f (q 0) (q 1)

/-- The **space-time domain** `{(t, x) : 0 < t < T, a(t) < x < b(t)}` of a population between the
moving boundaries `a` and `b`.

Source: Lorenzi–Murray–Ptashnyk (2020), Definition 3.2. -/
def spaceTimeDomain (T : ℝ) (a b : ℝ → ℝ) : Set (E 2) :=
  {q | 0 < q 0 ∧ q 0 < T ∧ a (q 0) < q 1 ∧ q 1 < b (q 0)}

/-- **The regularity `H¹(0, T; L²) ∩ L²(0, T; H²)` on the moving domain**: `ρ` and its weak
derivatives `∂ₜρ`, `∂ₓρ` and `∂ₓ²ρ` on the space-time domain are in `L²` of the domain; `ρ` is
bounded and at least `ρeq` almost everywhere.

Source: Lorenzi–Murray–Ptashnyk (2020), Definition 3.2. -/
def HasRegularity (U : Set (E 2)) (ρeq : ℝ) (ρ ρt ρx ρxx : ℝ → ℝ → ℝ) : Prop :=
  IsWeakDerivOn U ![1, 0] (spaceTime ρ) (spaceTime ρt) ∧
    IsWeakDerivOn U ![0, 1] (spaceTime ρ) (spaceTime ρx) ∧
    IsWeakDerivOn U ![0, 2] (spaceTime ρ) (spaceTime ρxx) ∧
    MemLp (spaceTime ρ) 2 (volume.restrict U) ∧ MemLp (spaceTime ρt) 2 (volume.restrict U) ∧
    MemLp (spaceTime ρx) 2 (volume.restrict U) ∧ MemLp (spaceTime ρxx) 2 (volume.restrict U) ∧
    (∀ᵐ q ∂volume.restrict U, ρeq ≤ spaceTime ρ q) ∧
    ∃ C : ℝ, ∀ᵐ q ∂volume.restrict U, spaceTime ρ q ≤ C

/-- The **initial data** `ρ_A⁰` on `[s₀, s₁*]` and `ρ_B⁰` on `[s₁*, s₂*]`: `C³` and at least the
equilibrium densities, as in Assumption 3.1 (iv), and, added to it, compatible with the boundary and
transmission conditions (3.1) at `t = 0`.

Source: Lorenzi–Murray–Ptashnyk (2020), Assumption 3.1 (iv), Eq. (2.24) and Eq. (3.1). -/
structure InitialData (p : Params) (s1 s2 : ℝ) (ρA0 ρB0 : ℝ → ℝ) : Prop where
  /-- The positions of the free boundaries are ordered. -/
  order : p.s0 < s1 ∧ s1 < s2
  /-- `ρ_A⁰` is `C³`. -/
  smoothA : ContDiffOn ℝ 3 ρA0 (Icc p.s0 s1)
  /-- `ρ_B⁰` is `C³`. -/
  smoothB : ContDiffOn ℝ 3 ρB0 (Icc s1 s2)
  /-- `ρ_A⁰ ≥ ρ_A^eq`. -/
  geA : ∀ x ∈ Icc p.s0 s1, p.ρeqA ≤ ρA0 x
  /-- `ρ_B⁰ ≥ ρ_B^eq`. -/
  geB : ∀ x ∈ Icc s1 s2, p.ρeqB ≤ ρB0 x
  /-- `x ↦ F_A(1/ρ_A⁰(x))` is differentiable, from inside, at both ends of `[s₀, s₁*]`, so that the
  conditions below are about its derivative, not about the value `0` that `derivWithin` takes where
  there is none. -/
  diffA : DifferentiableWithinAt ℝ (fun x => p.FA (1 / ρA0 x)) (Icc p.s0 s1) p.s0 ∧
    DifferentiableWithinAt ℝ (fun x => p.FA (1 / ρA0 x)) (Icc p.s0 s1) s1
  /-- `x ↦ F_B(1/ρ_B⁰(x))` is differentiable, from inside, at both ends of `[s₁*, s₂*]`. -/
  diffB : DifferentiableWithinAt ℝ (fun x => p.FB (1 / ρB0 x)) (Icc s1 s2) s1 ∧
    DifferentiableWithinAt ℝ (fun x => p.FB (1 / ρB0 x)) (Icc s1 s2) s2
  /-- No flux of the force at `s₀`. -/
  bc0 : derivWithin (fun x => p.FA (1 / ρA0 x)) (Icc p.s0 s1) p.s0 = 0
  /-- Balance of the forces at `s₁`. -/
  balance : p.FA (1 / ρA0 s1) / p.ηA = p.FB (1 / ρB0 s1) / p.ηB
  /-- Continuity of the velocities at `s₁`. -/
  velocity : derivWithin (fun x => p.FA (1 / ρA0 x)) (Icc p.s0 s1) s1 / (p.ηA * ρA0 s1) =
    derivWithin (fun x => p.FB (1 / ρB0 x)) (Icc s1 s2) s1 / (p.ηB * ρB0 s1)
  /-- The condition at the outer boundary `s₂`. -/
  bc2 : derivWithin (fun x => p.FB (1 / ρB0 x)) (Icc s1 s2) s2 / (p.ηB * ρB0 s2) =
    -(2 / p.ηB) * p.FB (1 / ρB0 s2)

/-- A **solution of the free-boundary problem** on `[0, T]` with the initial data `ρ_A⁰`, `ρ_B⁰`
and the initial positions `s₁*`, `s₂*` of the free boundaries: the positions `s₁, s₂` of the free
boundaries are in `W^{1,3}(0, T)`, are ordered and start at `s₁*`, `s₂*`; the densities have the
regularity `HasRegularity` on the moving domains and satisfy the expanded equations almost
everywhere. The weak time derivative equals `D(ρ) ∂ₓ²ρ + D'(ρ) (∂ₓρ)²` with weak spatial
derivatives, plus `G(ρ) ρ` for `A` only. Here `deriv D` is zero by convention where `D` is not
differentiable; no classical product rule at a kink is assumed. The conditions (3.1) and the
free-boundary equations (3.2) hold for almost every time, and the initial data hold in `L²`.

Source: adapted from Lorenzi–Murray–Ptashnyk (2020), Definition 3.2. -/
structure IsSolution (p : Params) (T s1 s2 : ℝ) (ρA0 ρB0 : ℝ → ℝ) (s₁ s₂ : ℝ → ℝ)
    (ρA ρB : ℝ → ℝ → ℝ) : Prop where
  /-- The positions of the free boundaries are in `W^{1,3}(0, T)`. -/
  regS : MemW13 T s₁ ∧ MemW13 T s₂
  /-- The free boundaries are ordered. -/
  order : ∀ t ∈ Icc 0 T, p.s0 < s₁ t ∧ s₁ t < s₂ t
  /-- The initial positions of the free boundaries. -/
  initS : s₁ 0 = s1 ∧ s₂ 0 = s2
  /-- Regularity of `ρ_A` and the expanded form of (2.18) almost everywhere. -/
  eqA : ∃ ρt ρx ρxx : ℝ → ℝ → ℝ,
    HasRegularity (spaceTimeDomain T (fun _ => p.s0) s₁) p.ρeqA ρA ρt ρx ρxx ∧
      ∀ᵐ q ∂volume.restrict (spaceTimeDomain T (fun _ => p.s0) s₁),
        spaceTime ρt q = p.DA (spaceTime ρA q) * spaceTime ρxx q +
          deriv p.DA (spaceTime ρA q) * spaceTime ρx q ^ 2 + p.G (spaceTime ρA q) * spaceTime ρA q
  /-- Regularity of `ρ_B` and the expanded form of (2.19) almost everywhere. -/
  eqB : ∃ ρt ρx ρxx : ℝ → ℝ → ℝ,
    HasRegularity (spaceTimeDomain T s₁ s₂) p.ρeqB ρB ρt ρx ρxx ∧
      ∀ᵐ q ∂volume.restrict (spaceTimeDomain T s₁ s₂),
        spaceTime ρt q = p.DB (spaceTime ρB q) * spaceTime ρxx q +
          deriv p.DB (spaceTime ρB q) * spaceTime ρx q ^ 2
  /-- For almost every time the densities are `C¹` in space on the closed intervals. -/
  smooth : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
    ContDiffOn ℝ 1 (ρA t) (Icc p.s0 (s₁ t)) ∧ ContDiffOn ℝ 1 (ρB t) (Icc (s₁ t) (s₂ t))
  /-- For almost every time the composite forces are differentiable, from inside, at the ends of the
  two intervals, so that the conditions (3.1) and (3.2) are about their derivatives. -/
  diff : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
    (DifferentiableWithinAt ℝ (fun x => p.FA (1 / ρA t x)) (Icc p.s0 (s₁ t)) p.s0 ∧
      DifferentiableWithinAt ℝ (fun x => p.FA (1 / ρA t x)) (Icc p.s0 (s₁ t)) (s₁ t)) ∧
    DifferentiableWithinAt ℝ (fun x => p.FB (1 / ρB t x)) (Icc (s₁ t) (s₂ t)) (s₁ t) ∧
      DifferentiableWithinAt ℝ (fun x => p.FB (1 / ρB t x)) (Icc (s₁ t) (s₂ t)) (s₂ t)
  /-- The conditions (3.1) and (3.2) for almost every time. -/
  boundary : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
    derivWithin (fun x => p.FA (1 / ρA t x)) (Icc p.s0 (s₁ t)) p.s0 = 0 ∧
    p.FA (1 / ρA t (s₁ t)) / p.ηA = p.FB (1 / ρB t (s₁ t)) / p.ηB ∧
    derivWithin (fun x => p.FA (1 / ρA t x)) (Icc p.s0 (s₁ t)) (s₁ t) / (p.ηA * ρA t (s₁ t)) =
      derivWithin (fun x => p.FB (1 / ρB t x)) (Icc (s₁ t) (s₂ t)) (s₁ t) /
        (p.ηB * ρB t (s₁ t)) ∧
    derivWithin (fun x => p.FB (1 / ρB t x)) (Icc (s₁ t) (s₂ t)) (s₂ t) /
        (p.ηB * ρB t (s₂ t)) = -(2 / p.ηB) * p.FB (1 / ρB t (s₂ t)) ∧
    deriv s₁ t = -(derivWithin (fun x => p.FA (1 / ρA t x)) (Icc p.s0 (s₁ t)) (s₁ t) /
      (p.ηA * ρA t (s₁ t))) ∧
    deriv s₂ t = (2 / p.ηB) * p.FB (1 / ρB t (s₂ t))
  /-- The initial data in `L²`. -/
  initA : Tendsto (fun t => ∫ x in Ioo p.s0 (min (s₁ t) s1), (ρA t x - ρA0 x) ^ 2)
    (𝓝[>] 0) (𝓝 0)
  /-- The initial data in `L²`. -/
  initB : Tendsto (fun t => ∫ x in Ioo (max (s₁ t) s1) (min (s₂ t) s2), (ρB t x - ρB0 x) ^ 2)
    (𝓝[>] 0) (𝓝 0)

/-- A **travelling-wave solution** of the free-boundary problem with the speed `c`, the width `ℓ`
of population `B` and its mass `M`: the densities `ρ_A` on `(-∞, 0]` and `ρ_B` on `[0, ℓ]` in the
variable `z = x - c t` satisfy `-c ρ_A' = (D_A(ρ_A) ρ_A')' + G(ρ_A) ρ_A` and
`-c ρ_B' = (D_B(ρ_B) ρ_B')'`, the force balance `F_A(1/ρ_A)/η_A = F_B(1/ρ_B)/η_B` and the
conditions `c ρ_A = -D_A ρ_A'` and `c (ρ_A - ρ_B) = -(D_A ρ_A' - D_B ρ_B')` at `z = 0`, and
`c = (2 / η_B) F_B(1/ρ_B)` and `c ρ_B = -D_B ρ_B'` at `z = ℓ`, with `ρ_A → ρ^M` at `-∞` and
`∫₀^ℓ ρ_B = M`.

Source: Lorenzi–Murray–Ptashnyk (2020), Section 4, Eqs. (2.18), (2.19), (2.22) in the variable
`z = x - c t` and Eqs. (4.10), (4.11). -/
structure IsTravelingWave (p : Params) (c ℓ M : ℝ) (ρA ρB : ℝ → ℝ) : Prop where
  /-- The speed is positive. -/
  c_pos : 0 < c
  /-- The width is positive. -/
  ℓ_pos : 0 < ℓ
  /-- `ρ_A` is differentiable on `(-∞, 0]`. -/
  diffA : DifferentiableOn ℝ ρA (Iic 0)
  /-- `ρ_B` is differentiable on `[0, ℓ]`. -/
  diffB : DifferentiableOn ℝ ρB (Icc 0 ℓ)
  /-- The flux `D_A(ρ_A) ρ_A'` is differentiable. -/
  fluxA : DifferentiableOn ℝ (fun z => p.DA (ρA z) * derivWithin ρA (Iic 0) z) (Iic 0)
  /-- The flux `D_B(ρ_B) ρ_B'` is differentiable. -/
  fluxB : DifferentiableOn ℝ (fun z => p.DB (ρB z) * derivWithin ρB (Icc 0 ℓ) z) (Icc 0 ℓ)
  /-- The equation of population `A`. -/
  eqA : ∀ z < 0, -c * deriv ρA z =
    deriv (fun z => p.DA (ρA z) * derivWithin ρA (Iic 0) z) z + p.G (ρA z) * ρA z
  /-- The equation of population `B`. -/
  eqB : ∀ z ∈ Ioo 0 ℓ, -c * deriv ρB z =
    deriv (fun z => p.DB (ρB z) * derivWithin ρB (Icc 0 ℓ) z) z
  /-- The force balance at `z = 0`. -/
  balance : p.FA (1 / ρA 0) / p.ηA = p.FB (1 / ρB 0) / p.ηB
  /-- The speed of the inner boundary at `z = 0`. -/
  speedA : c * ρA 0 = -(p.DA (ρA 0) * derivWithin ρA (Iic 0) 0)
  /-- The transmission of the fluxes at `z = 0`. -/
  flux0 : c * (ρA 0 - ρB 0) = -(p.DA (ρA 0) * derivWithin ρA (Iic 0) 0 -
    p.DB (ρB 0) * derivWithin ρB (Icc 0 ℓ) 0)
  /-- The speed of the outer boundary at `z = ℓ`. -/
  speedB : c = (2 / p.ηB) * p.FB (1 / ρB ℓ)
  /-- The flux at `z = ℓ`. -/
  fluxℓ : c * ρB ℓ = -(p.DB (ρB ℓ) * derivWithin ρB (Icc 0 ℓ) ℓ)
  /-- `ρ_A` tends to the critical density at `-∞`. -/
  limit : Tendsto ρA atBot (𝓝 p.ρM)
  /-- The mass of population `B` is `M`. -/
  mass : ∫ z in (0 : ℝ)..ℓ, ρB z = M

end Domains.Biology.CancerGenomics.TwoPopulationFreeBoundary
