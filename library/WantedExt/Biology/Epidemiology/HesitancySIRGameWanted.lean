/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Order.LocalExtr
public import MathlibExt.Analysis.FunctionSpaces.SobolevInterval1D

/-!
# A zero-sum vaccination game on a hesitancy-structured SIR system

Garavello, Rossi and Sylla structure the susceptibles by their leaning towards vaccination
`ξ ∈ [0, 1]` (`ξ = 0`: never vaccinates, `ξ = 1`: certainly vaccinates), with density `S(t, ξ)`,
and let `I(t)` be the density of infected individuals. Two players act through controls
`u₁(t) ∈ [0, M₁]` (a public-health authority promoting vaccination) and `u₂(t) ∈ [0, M₂]`
(anti-vaccination campaigning), and the state evolves by the transport equation coupled to an ODE

  `∂ₜS + ∂_ξ(g(ξ, u₁, u₂) S) = -(f(ξ) + α(I)) S`,   `I' = -β I + α(I) ∫₀¹ S(t, ξ) dξ`.

Player 1 minimizes and player 2 maximizes the discounted cost
`𝓕(S₀, I₀, u₁, u₂) = ∫₀^∞ e^{-θt} ℓ(I(t), u₁(t), u₂(t)) dt` with
`ℓ(I, u₁, u₂) = κ (I + u₁) - u₂ - ∫₀¹ g(ξ, u₁, u₂) dξ`. This file defines the model, its weak
solutions, the cost, the non-anticipating strategies, the lower and upper values of the game, the
Hamiltonians and viscosity solutions of the Hamilton–Jacobi–Isaacs equation, and states the
source's results:

* `existsUnique_isSolution`, `IsSolution.bounds`, `IsSolution.memW12`, `IsSolution.stability`:
  well-posedness of the state system with its `L¹`, `L²` and `I` bounds, propagation of `H¹`
  regularity, and stability in `L¹ × ℝ` (Theorems 2.3 and 2.4);
* `exists_isMinOn_cost`, `exists_isMaxOn_cost`: existence of an optimal reply of each player to
  a fixed control of the other, for a flux affine in the controls (Theorem 2.5);
* `lowerValue_eq`, `upperValue_eq`: the dynamic programming principle (Theorem 2.9);
* `isViscositySolution_lowerValue`, `isViscositySolution_upperValue`: the lower and upper values
  are viscosity solutions of the Hamilton–Jacobi–Isaacs equations with the lower and upper
  Hamiltonians (Theorem 2.11).

## Conventions

* `L2` is `L²((0, 1))` (`Lp ℝ 2` for Lebesgue measure on `(0, 1)`), a Hilbert space; a state is
  `(S, I) ∈ L2 × ℝ`, and `0 ≤ S` is the order of `L2` (`S ≥ 0` almost everywhere).
* A trajectory is a pair `S : ℝ → L2`, `I : ℝ → ℝ`; only its values for `t ≥ 0` matter.
* A control is a measurable map `u : ℝ → ℝ` with values in `[0, M]` (`controls M`); every
  element of the source's `L^∞((0, ∞); [0, M])` has such a representative, and the cost and the
  solutions depend on a control only through its values almost everywhere on `(0, ∞)`.
* The weak derivative in `ξ` is `IsWeakDeriv1D 1`, and `H¹((0, 1))` is `MemW12 1`.
* `∂_ξ g` is the derivative of `ξ ↦ g(ξ, u, v)` within `[0, 1]` (`derivWithin`).
* Integrals are Lebesgue integrals, `0` for an integrand that is not integrable; suprema and
  infima are those of `ℝ`, over nonempty index types (the source's minima and maxima, and its
  infima and suprema of bounded families).

## References

* M. Garavello, E. Rossi and A. Sylla, "Differential Games for a Mixed ODE-PDE System",
  arXiv:2412.12712 (2024): Section 2, hypotheses (α), (F), (G) and (G-1), Definitions 2.1, 2.2,
  2.6, 2.7, 2.8 and 2.10, Theorems 2.3, 2.4, 2.5, 2.9 and 2.11, the cost (2.16)–(2.18) and the
  Hamiltonians (2.22)–(2.24), and the proof of Theorem 2.5 in Section 3.2,
  <https://doi.org/10.48550/arXiv.2412.12712>. Published version: SIAM Journal on Control and
  Optimization 63 (2025) 3557–3587, <https://doi.org/10.1137/24m1699760>.
-/

open MeasureTheory Set Real
open scoped ContDiff
open WantedExt.Biology.Epidemiology.SISRecruitmentFreeBoundaryWanted (IsWeakDeriv1D MemW12)

@[expose] public section

namespace WantedExt.Biology.Epidemiology.HesitancySIRGameWanted

/-- Lebesgue measure on the leaning interval `(0, 1)`. -/
noncomputable abbrev μI : Measure ℝ := volume.restrict (Ioo 0 1)

/-- The Hilbert space `L²((0, 1))` of susceptible densities over the leaning `ξ`. -/
abbrev L2 : Type := Lp ℝ 2 μI

/-- The `L¹((0, 1))` norm `∫₀¹ |S(ξ)| dξ` of a density `S ∈ L²((0, 1))`. -/
noncomputable def l1Norm (S : L2) : ℝ := ∫ ξ, |S ξ| ∂μI

/-- **The data of the hesitancy-structured SIR game:** the infection rate `α`, the removal rate
`β`, the vaccination rate `f` by leaning, the opinion flux `g(ξ, u₁, u₂)`, and the maximal
strengths `M₁` and `M₂` of the two controls.

Source: M. Garavello, E. Rossi and A. Sylla, "Differential Games for a Mixed ODE-PDE System",
arXiv:2412.12712, Section 1, system (1.1), and Section 2, (2.1). -/
structure Params where
  /-- The infection rate `α`. -/
  α : ℝ → ℝ
  /-- The removal rate `β` (deaths and recoveries of infected individuals). -/
  β : ℝ
  /-- The vaccination rate `f(ξ)` of susceptibles with leaning `ξ`. -/
  f : ℝ → ℝ
  /-- The opinion flux `g(ξ, u₁, u₂)`. -/
  g : ℝ → ℝ → ℝ → ℝ
  /-- The maximal strength `M₁` of the first player's control. -/
  M₁ : ℝ
  /-- The maximal strength `M₂` of the second player's control. -/
  M₂ : ℝ

namespace Params

variable (P : Params)

/-- **The hypotheses of the model, with flux constant `γ`:** `β, M₁, M₂ > 0`, and

* (α) `α` maps `[0, ∞)` to `[0, ∞)`, is Lipschitz on `[0, ∞)` and has `α(0) = 0`;
* (F) `f` maps `[0, 1]` to `[0, 1]`, is Lipschitz and non-decreasing on `[0, 1]`, with
  `f(0) = 0` and `f(1) = 1`;
* (G) `g` is continuous on `[0, 1] × [0, M₁] × [0, M₂]`; for every `(u, v) ∈ [0, M₁] × [0, M₂]`,
  `ξ ↦ g(ξ, u, v)` is twice continuously differentiable on `[0, 1]` and vanishes at `ξ = 0` and
  `ξ = 1`; and `γ > 0` bounds `|∂_ξ g(ξ, u, v)|` on `[0, 1] × [0, M₁] × [0, M₂]`.

Source: M. Garavello, E. Rossi and A. Sylla, "Differential Games for a Mixed ODE-PDE System",
arXiv:2412.12712, Section 1 (`β > 0`) and Section 2, (2.1) and hypotheses (α), (F) and (G). -/
def Hypotheses (γ : ℝ) : Prop :=
  0 < P.β ∧ 0 < P.M₁ ∧ 0 < P.M₂ ∧
    (MapsTo P.α (Ici 0) (Ici 0) ∧ (∃ L, LipschitzOnWith L P.α (Ici 0)) ∧ P.α 0 = 0) ∧
    (MapsTo P.f (Icc 0 1) (Icc 0 1) ∧ (∃ L, LipschitzOnWith L P.f (Icc 0 1)) ∧
      MonotoneOn P.f (Icc 0 1) ∧ P.f 0 = 0 ∧ P.f 1 = 1) ∧
    ContinuousOn (fun p : ℝ × ℝ × ℝ => P.g p.1 p.2.1 p.2.2)
      (Icc 0 1 ×ˢ Icc 0 P.M₁ ×ˢ Icc 0 P.M₂) ∧
    (∀ u ∈ Icc 0 P.M₁, ∀ v ∈ Icc 0 P.M₂,
      ContDiffOn ℝ 2 (fun ξ => P.g ξ u v) (Icc 0 1) ∧ P.g 0 u v = 0 ∧ P.g 1 u v = 0 ∧
        ∀ ξ ∈ Icc 0 1, |derivWithin (fun x => P.g x u v) (Icc 0 1) ξ| ≤ γ) ∧
    0 < γ

/-- **Uniform `C²` bound on the flux:** one constant bounds `|∂²_ξξ g(ξ, u, v)|` on
`[0, 1] × [0, M₁] × [0, M₂]` (the second derivative of `ξ ↦ g(ξ, u, v)` within `[0, 1]`). Hypothesis
(G) gives a bound for each `(u, v)` alone, which does not suffice to propagate `H¹` regularity. -/
def UniformSpatialC2Bound : Prop :=
  ∃ K : ℝ, ∀ u ∈ Icc 0 P.M₁, ∀ v ∈ Icc 0 P.M₂, ∀ ξ ∈ Icc (0 : ℝ) 1,
    |iteratedDerivWithin 2 (fun x => P.g x u v) (Icc 0 1) ξ| ≤ K

end Params

/-- **Admissible controls** of strength at most `M`: measurable maps with values in `[0, M]`,
representatives of the source's `L^∞((0, ∞); [0, M])`.

Source: M. Garavello, E. Rossi and A. Sylla, "Differential Games for a Mixed ODE-PDE System",
arXiv:2412.12712, Section 2, (2.1). -/
def controls (M : ℝ) : Set (ℝ → ℝ) := {u | Measurable u ∧ ∀ t, u t ∈ Icc 0 M}

/-- **Solution on `[0, T]`.** With controls `u₁`, `u₂` and initial datum `(S₀, I₀)`, the pair
`(S, I)` is a solution on `[0, T]` when

* `S` is continuous from `[0, T]` into `L²((0, 1))` with `S(t) ≥ 0`, and `I` is continuous on
  `[0, T]` with `I(t) ≥ 0`;
* for every smooth `φ` whose support is compact and contained in `(-∞, T) × (0, 1)`,
  `∫₀ᵀ ∫₀¹ S (∂ₜφ + g(ξ, u₁(t), u₂(t)) ∂_ξφ - (f(ξ) + α(I(t))) φ) dξ dt + ∫₀¹ S₀ φ(0, ξ) dξ = 0`;
* `I(t) = I₀ - ∫₀ᵗ β I + ∫₀ᵗ α(I(τ)) ∫₀¹ S(τ, ξ) dξ dτ` for every `t ∈ [0, T]`.

The source's weak formulation integrates over `t ∈ (0, ∞)`, where the test function vanishes for
`t ≥ T`.

Source: M. Garavello, E. Rossi and A. Sylla, "Differential Games for a Mixed ODE-PDE System",
arXiv:2412.12712, Section 2, Definition 2.1, (2.6) and (2.7). -/
def IsSolutionOn (P : Params) (T : ℝ) (u₁ u₂ : ℝ → ℝ) (S₀ : L2) (I₀ : ℝ) (S : ℝ → L2)
    (I : ℝ → ℝ) : Prop :=
  ContinuousOn S (Icc 0 T) ∧ (∀ t ∈ Icc 0 T, 0 ≤ S t) ∧ ContinuousOn I (Icc 0 T) ∧
    (∀ t ∈ Icc 0 T, 0 ≤ I t) ∧
    (∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Iio T ×ˢ Ioo 0 1 →
      (∫ t in Ioo 0 T, ∫ ξ in Ioo 0 1,
          S t ξ * (fderiv ℝ φ (t, ξ) (1, 0) + P.g ξ (u₁ t) (u₂ t) * fderiv ℝ φ (t, ξ) (0, 1) -
            (P.f ξ + P.α (I t)) * φ (t, ξ))) +
        ∫ ξ in Ioo 0 1, S₀ ξ * φ (0, ξ) = 0) ∧
    ∀ t ∈ Icc 0 T,
      I t = I₀ - (∫ τ in (0 : ℝ)..t, P.β * I τ) +
        ∫ τ in (0 : ℝ)..t, P.α (I τ) * ∫ ξ, S τ ξ ∂μI

/-- **Global solution:** a solution on `[0, T]` (`IsSolutionOn`) for every `T > 0`.

Source: M. Garavello, E. Rossi and A. Sylla, "Differential Games for a Mixed ODE-PDE System",
arXiv:2412.12712, Section 2, Definition 2.2. -/
def IsSolution (P : Params) (u₁ u₂ : ℝ → ℝ) (S₀ : L2) (I₀ : ℝ) (S : ℝ → L2) (I : ℝ → ℝ) :
    Prop :=
  ∀ T > 0, IsSolutionOn P T u₁ u₂ S₀ I₀ S I

/-- **The solution of the state system** for controls `u₁`, `u₂` and initial datum `(S₀, I₀)`:
a global solution (`IsSolution`) when one exists, and `(0, 0)` otherwise. For admissible data it
exists and is unique for `t ≥ 0` (`existsUnique_isSolution`); it is the source's
`(S_{u₁,u₂}, I_{u₁,u₂})`.

Source: M. Garavello, E. Rossi and A. Sylla, "Differential Games for a Mixed ODE-PDE System",
arXiv:2412.12712, Section 2, Theorem 2.3 and Remark 2.4, (2.15). -/
noncomputable def solution (P : Params) (u₁ u₂ : ℝ → ℝ) (S₀ : L2) (I₀ : ℝ) :
    (ℝ → L2) × (ℝ → ℝ) :=
  open Classical in
  if h : ∃ Y : (ℝ → L2) × (ℝ → ℝ), IsSolution P u₁ u₂ S₀ I₀ Y.1 Y.2 then h.choose
  else (fun _ => 0, fun _ => 0)

/-- **Running cost** `ℓ(I, u₁, u₂) = κ (I + u₁) - u₂ - ∫₀¹ g(ξ, u₁, u₂) dξ`.

Source: M. Garavello, E. Rossi and A. Sylla, "Differential Games for a Mixed ODE-PDE System",
arXiv:2412.12712, Section 2, (2.17). -/
noncomputable def runningCost (P : Params) (κ I u₁ u₂ : ℝ) : ℝ :=
  κ * (I + u₁) - u₂ - ∫ ξ in Ioo 0 1, P.g ξ u₁ u₂

/-- **Discounted cost** `𝓕(S₀, I₀, u₁, u₂) = ∫₀^∞ e^{-θt} ℓ(I(t), u₁(t), u₂(t)) dt`, with `I` the
infected density of the solution of the state system (`solution`) for the controls `u₁`, `u₂`
and the initial datum `(S₀, I₀)`. Player 1 minimizes it and player 2 maximizes it.

Source: M. Garavello, E. Rossi and A. Sylla, "Differential Games for a Mixed ODE-PDE System",
arXiv:2412.12712, Section 2, (2.16) and (2.18). -/
noncomputable def cost (P : Params) (κ θ : ℝ) (S₀ : L2) (I₀ : ℝ) (u₁ u₂ : ℝ → ℝ) : ℝ :=
  ∫ t in Ioi 0, exp (-(θ * t)) * runningCost P κ ((solution P u₁ u₂ S₀ I₀).2 t) (u₁ t) (u₂ t)

/-- **Non-anticipating strategies** answering controls of strength at most `M'` with controls of
strength at most `M`: maps `σ` sending `controls M'` into `controls M` such that, for every
`t > 0`, two controls of `controls M'` that agree almost everywhere on `[0, t]` have answers that
agree almost everywhere on `[0, t]`. The first player's strategies are `strategies M₁ M₂` (the
source's `Γ`) and the second player's `strategies M₂ M₁` (the source's `Δ`).

Source: M. Garavello, E. Rossi and A. Sylla, "Differential Games for a Mixed ODE-PDE System",
arXiv:2412.12712, Section 2, Definitions 2.6 and 2.7. -/
def strategies (M M' : ℝ) : Set ((ℝ → ℝ) → ℝ → ℝ) :=
  {σ | (∀ u ∈ controls M', σ u ∈ controls M) ∧
    ∀ t > 0, ∀ u ∈ controls M', ∀ v ∈ controls M',
      u =ᵐ[volume.restrict (Icc 0 t)] v → σ u =ᵐ[volume.restrict (Icc 0 t)] σ v}

/-- **Lower value** `V(S₀, I₀) = inf_{σ ∈ Γ} sup_{u₂ ∈ 𝒰₂} 𝓕(S₀, I₀, σ(u₂), u₂)`.

Source: M. Garavello, E. Rossi and A. Sylla, "Differential Games for a Mixed ODE-PDE System",
arXiv:2412.12712, Section 2, Definition 2.8, (2.19). -/
noncomputable def lowerValue (P : Params) (κ θ : ℝ) (S₀ : L2) (I₀ : ℝ) : ℝ :=
  ⨅ σ : strategies P.M₁ P.M₂, ⨆ u₂ : controls P.M₂, cost P κ θ S₀ I₀ (σ.1 u₂.1) u₂.1

/-- **Upper value** `U(S₀, I₀) = sup_{σ ∈ Δ} inf_{u₁ ∈ 𝒰₁} 𝓕(S₀, I₀, u₁, σ(u₁))`.

Source: M. Garavello, E. Rossi and A. Sylla, "Differential Games for a Mixed ODE-PDE System",
arXiv:2412.12712, Section 2, Definition 2.8, (2.19). -/
noncomputable def upperValue (P : Params) (κ θ : ℝ) (S₀ : L2) (I₀ : ℝ) : ℝ :=
  ⨆ σ : strategies P.M₂ P.M₁, ⨅ u₁ : controls P.M₁, cost P κ θ S₀ I₀ u₁.1 (σ.1 u₁.1)

/-- **Pre-Hamiltonian.** For a state `(S, I)` with `S ∈ H¹((0, 1))` of weak derivative `S'`, a
dual variable `(p, q) ∈ L²((0, 1)) × ℝ` and control values `u₁`, `u₂`,
`𝓗 = ⟨∂_ξ(g S) + (f + α(I)) S, p⟩_{L²} + (β I - α(I) ∫₀¹ S) q - ℓ(I, u₁, u₂)`, where
`∂_ξ(g S) = (∂_ξ g) S + g S'` with `g = g(·, u₁, u₂)`.

Source: M. Garavello, E. Rossi and A. Sylla, "Differential Games for a Mixed ODE-PDE System",
arXiv:2412.12712, Section 2, (2.22). -/
noncomputable def preHamiltonian (P : Params) (κ : ℝ) (S S' : L2) (I : ℝ) (p : L2) (q u₁ u₂ : ℝ) :
    ℝ :=
  (∫ ξ, (derivWithin (fun x => P.g x u₁ u₂) (Icc 0 1) ξ * S ξ + P.g ξ u₁ u₂ * S' ξ +
      (P.f ξ + P.α I) * S ξ) * p ξ ∂μI) +
    (P.β * I - P.α I * ∫ ξ, S ξ ∂μI) * q - runningCost P κ I u₁ u₂

/-- **Lower Hamiltonian** `𝓗₋(Y, P) = min_{u₂ ∈ [0, M₂]} max_{u₁ ∈ [0, M₁]} 𝓗(Y, P, u₁, u₂)`, for
`Y = (S, I)` with weak derivative `S'` of `S` and `P = (p, q)`.

Source: M. Garavello, E. Rossi and A. Sylla, "Differential Games for a Mixed ODE-PDE System",
arXiv:2412.12712, Section 2, (2.23). -/
noncomputable def lowerHamiltonian (P : Params) (κ : ℝ) (S S' : L2) (I : ℝ) (p : L2) (q : ℝ) :
    ℝ :=
  ⨅ u₂ : Icc 0 P.M₂, ⨆ u₁ : Icc 0 P.M₁, preHamiltonian P κ S S' I p q u₁ u₂

/-- **Upper Hamiltonian** `𝓗⁺(Y, P) = max_{u₁ ∈ [0, M₁]} min_{u₂ ∈ [0, M₂]} 𝓗(Y, P, u₁, u₂)`, for
`Y = (S, I)` with weak derivative `S'` of `S` and `P = (p, q)`.

Source: M. Garavello, E. Rossi and A. Sylla, "Differential Games for a Mixed ODE-PDE System",
arXiv:2412.12712, Section 2, (2.24). -/
noncomputable def upperHamiltonian (P : Params) (κ : ℝ) (S S' : L2) (I : ℝ) (p : L2) (q : ℝ) :
    ℝ :=
  ⨆ u₁ : Icc 0 P.M₁, ⨅ u₂ : Icc 0 P.M₂, preHamiltonian P κ S S' I p q u₁ u₂

/-- **Nonnegative `H¹` states:** triples `((S, S'), I)` with `S' ∈ L²((0, 1))` the weak derivative
of `S ∈ L²((0, 1))`, `S ≥ 0` and `I ≥ 0`. With the topology of `(L² × L²) × ℝ` this is the set of
nonnegative states of `H¹((0, 1)) × ℝ`, with the topology of the norm of `H¹((0, 1)) × ℝ`.

Source: M. Garavello, E. Rossi and A. Sylla, "Differential Games for a Mixed ODE-PDE System",
arXiv:2412.12712, Section 2, the state space of (2.25). -/
def h1States : Set ((L2 × L2) × ℝ) :=
  {z | IsWeakDeriv1D 1 z.1.1 z.1.2 ∧ 0 ≤ z.1.1 ∧ 0 ≤ z.2}

/-- **Viscosity solution** of `θ W + 𝓗(Y, ∇W) = 0` on the nonnegative states of
`H¹((0, 1)) × ℝ` (`h1States`), for a Hamiltonian `H S S' I p q` taking the weak derivative `S'`
of `S`. The function `W` is continuous on `h1States` (in the norm of `H¹((0, 1)) × ℝ`), and for
every continuously differentiable `φ : L²((0, 1)) × ℝ → ℝ` and every state `Y₀ = (S₀, I₀)` of
`h1States`, with weak derivative `S₀'` of `S₀` and gradient `∇φ(Y₀) = (∇_S φ(Y₀), ∂_I φ(Y₀))` in
`L²((0, 1)) × ℝ`:

* if `Y₀` is a local maximum of `W - φ` on `h1States`, then `θ W(Y₀) + H(Y₀, ∇φ(Y₀)) ≤ 0`
  (sub-solution);
* if `Y₀` is a local minimum of `W - φ` on `h1States`, then `θ W(Y₀) + H(Y₀, ∇φ(Y₀)) ≥ 0`
  (super-solution).

The source states the definition on all of `H¹((0, 1)) × ℝ`; the game's values are defined only
for nonnegative states, on which continuity and local extrema are taken here.

Source: M. Garavello, E. Rossi and A. Sylla, "Differential Games for a Mixed ODE-PDE System",
arXiv:2412.12712, Section 2, Definition 2.10, (2.25). -/
def IsViscositySolution (θ : ℝ) (H : L2 → L2 → ℝ → L2 → ℝ → ℝ) (W : L2 → ℝ → ℝ) : Prop :=
  ContinuousOn (fun z : (L2 × L2) × ℝ => W z.1.1 z.2) h1States ∧
    ∀ φ : L2 × ℝ → ℝ, ContDiff ℝ 1 φ → ∀ z ∈ h1States,
      (IsLocalMaxOn (fun y : (L2 × L2) × ℝ => W y.1.1 y.2 - φ (y.1.1, y.2)) h1States z →
        θ * W z.1.1 z.2 +
            H z.1.1 z.1.2 z.2 (gradient (fun S => φ (S, z.2)) z.1.1)
              (deriv (fun I => φ (z.1.1, I)) z.2) ≤ 0) ∧
      (IsLocalMinOn (fun y : (L2 × L2) × ℝ => W y.1.1 y.2 - φ (y.1.1, y.2)) h1States z →
        0 ≤ θ * W z.1.1 z.2 +
            H z.1.1 z.1.2 z.2 (gradient (fun S => φ (S, z.2)) z.1.1)
              (deriv (fun I => φ (z.1.1, I)) z.2))

/-- **Well-posedness of the state system** (Garavello, Rossi and Sylla, Theorem 2.3). Under
hypotheses (α), (F) and (G) with flux constant `γ` (`Params.Hypotheses`), for admissible controls
`u₁ ∈ controls M₁`, `u₂ ∈ controls M₂` and an initial datum with `S₀ ≥ 0` in `L²((0, 1))` and
`I₀ ≥ 0`, the system has a global solution `(S, I)` (`IsSolution`), and every global solution
`(S', I')` for the same data has `S'(t) = S(t)` in `L²((0, 1))` and `I'(t) = I(t)` for every
`t ≥ 0`.

Source: M. Garavello, E. Rossi and A. Sylla, "Differential Games for a Mixed ODE-PDE System",
arXiv:2412.12712, Section 2, Theorem 2.3. -/
theorem_wanted existsUnique_isSolution {P : Params} {γ : ℝ} (hP : P.Hypotheses γ)
    {u₁ u₂ : ℝ → ℝ} (hu₁ : u₁ ∈ controls P.M₁) (hu₂ : u₂ ∈ controls P.M₂) {S₀ : L2} (hS₀ : 0 ≤ S₀)
    {I₀ : ℝ} (hI₀ : 0 ≤ I₀) :
    ∃ S : ℝ → L2, ∃ I : ℝ → ℝ, IsSolution P u₁ u₂ S₀ I₀ S I ∧
      ∀ S' : ℝ → L2, ∀ I' : ℝ → ℝ, IsSolution P u₁ u₂ S₀ I₀ S' I' →
        ∀ t, 0 ≤ t → S' t = S t ∧ I' t = I t

/-- **Bounds on the solution** (Garavello, Rossi and Sylla, Theorem 2.3, (2.10) and (2.11)). Under
hypotheses (α), (F) and (G) with flux constant `γ` (`Params.Hypotheses`), for admissible controls
and an initial datum with `S₀ ≥ 0` and `I₀ ≥ 0`, a global solution `(S, I)` (`IsSolution`)
satisfies, for every `t > 0`, `‖S(t)‖_{L¹} ≤ ‖S₀‖_{L¹}` (`l1Norm`),
`‖S(t)‖_{L²} ≤ e^{tγ/2} ‖S₀‖_{L²}` and `I(t) ≤ ‖S₀‖_{L¹} + I₀`.

Source: M. Garavello, E. Rossi and A. Sylla, "Differential Games for a Mixed ODE-PDE System",
arXiv:2412.12712, Section 2, Theorem 2.3, (2.10) and (2.11). -/
theorem_wanted IsSolution.bounds {P : Params} {γ : ℝ} (hP : P.Hypotheses γ) {u₁ u₂ : ℝ → ℝ}
    (hu₁ : u₁ ∈ controls P.M₁) (hu₂ : u₂ ∈ controls P.M₂) {S₀ : L2} (hS₀ : 0 ≤ S₀) {I₀ : ℝ}
    (hI₀ : 0 ≤ I₀) {S : ℝ → L2} {I : ℝ → ℝ} (h : IsSolution P u₁ u₂ S₀ I₀ S I) {t : ℝ}
    (ht : 0 < t) :
    l1Norm (S t) ≤ l1Norm S₀ ∧ ‖S t‖ ≤ exp (t * γ / 2) * ‖S₀‖ ∧ I t ≤ l1Norm S₀ + I₀

/-- **Propagation of `H¹` regularity** (Garavello, Rossi and Sylla, Theorem 2.3). Under
hypotheses (α), (F) and (G) with flux constant `γ` (`Params.Hypotheses`) and a bound on
`|∂²_ξξ g|` that is uniform over the control box (`Params.UniformSpatialC2Bound`, added here), for
admissible controls and an initial datum with `S₀ ≥ 0` and `I₀ ≥ 0`, if `S₀ ∈ H¹((0, 1))`
(`MemW12 1`), then a global solution `(S, I)` (`IsSolution`) has `S(t) ∈ H¹((0, 1))` for every
`t > 0`.

Source: M. Garavello, E. Rossi and A. Sylla, "Differential Games for a Mixed ODE-PDE System",
arXiv:2412.12712, Section 2, Theorem 2.3. -/
theorem_wanted IsSolution.memW12 {P : Params} {γ : ℝ} (hP : P.Hypotheses γ)
    (h₂ : P.UniformSpatialC2Bound) {u₁ u₂ : ℝ → ℝ}
    (hu₁ : u₁ ∈ controls P.M₁) (hu₂ : u₂ ∈ controls P.M₂) {S₀ : L2} (hS₀ : 0 ≤ S₀) {I₀ : ℝ}
    (hI₀ : 0 ≤ I₀) (hS₀' : MemW12 1 S₀) {S : ℝ → L2} {I : ℝ → ℝ}
    (h : IsSolution P u₁ u₂ S₀ I₀ S I) {t : ℝ} (ht : 0 < t) :
    MemW12 1 (S t)

/-- **Stability in `L¹ × ℝ`** (Garavello, Rossi and Sylla, Theorem 2.4). Under hypotheses (α),
(F) and (G) with flux constant `γ` (`Params.Hypotheses`), let `L` be a Lipschitz constant of `α`
on `[0, ∞)`, fix admissible controls, and let `(S, I)` and `(S̄, Ī)` be global solutions
(`IsSolution`) with initial data `(S₀, I₀)` and `(S̄₀, Ī₀)`, where `S₀, S̄₀ ≥ 0` and
`I₀, Ī₀ ≥ 0`. With `K₁ = β + L ‖S₀‖_{L¹}`, `K₂ = L ‖S̄₀‖_{L¹}` and
`𝒦_t = K₂ + L |Ī₀| e^{K₁ t}`, for every `t > 0`, `‖S(t) - S̄(t)‖_{L¹} + |I(t) - Ī(t)|` is at most
`(‖S₀ - S̄₀‖_{L¹} + e^{K₁ t} |I₀ - Ī₀|) (1 + t e^{K₂ t} 𝒦_t exp(t e^{K₂ t} 𝒦_t))`.

The source states the estimate with the least Lipschitz constant `Lip(α)`; its right-hand side
increases with `L`, so the two statements are equivalent.

Source: M. Garavello, E. Rossi and A. Sylla, "Differential Games for a Mixed ODE-PDE System",
arXiv:2412.12712, Section 2, Theorem 2.4, (2.12)–(2.14). -/
theorem_wanted IsSolution.stability {P : Params} {γ : ℝ} (hP : P.Hypotheses γ) {L : NNReal}
    (hL : LipschitzOnWith L P.α (Ici 0)) {u₁ u₂ : ℝ → ℝ} (hu₁ : u₁ ∈ controls P.M₁)
    (hu₂ : u₂ ∈ controls P.M₂) {S₀ S₀' : L2} (hS₀ : 0 ≤ S₀) (hS₀' : 0 ≤ S₀') {I₀ I₀' : ℝ}
    (hI₀ : 0 ≤ I₀) (hI₀' : 0 ≤ I₀') {S S' : ℝ → L2} {I I' : ℝ → ℝ}
    (h : IsSolution P u₁ u₂ S₀ I₀ S I) (h' : IsSolution P u₁ u₂ S₀' I₀' S' I') {t : ℝ}
    (ht : 0 < t) :
    l1Norm (S t - S' t) + |I t - I' t| ≤
      (l1Norm (S₀ - S₀') + exp ((P.β + L * l1Norm S₀) * t) * |I₀ - I₀'|) *
        (1 + t * exp (L * l1Norm S₀' * t) *
            (L * l1Norm S₀' + L * |I₀'| * exp ((P.β + L * l1Norm S₀) * t)) *
          exp (t * exp (L * l1Norm S₀' * t) *
            (L * l1Norm S₀' + L * |I₀'| * exp ((P.β + L * l1Norm S₀) * t))))

/-- **Optimal reply of the first player** (Garavello, Rossi and Sylla, Theorem 2.5 (i)). Under
hypotheses (α), (F) and (G) with flux constant `γ` (`Params.Hypotheses`), for a flux affine in the
controls, `g(ξ, u, v) = g₁(ξ) + g₂(ξ) u + g₃(ξ) v` on `[0, 1] × [0, M₁] × [0, M₂]`, constants
`κ, θ > 0` and an initial datum with `S₀ ≥ 0` and `I₀ ≥ 0`: for every `u₂ ∈ controls M₂`, the map
`u₁ ↦ 𝓕(S₀, I₀, u₁, u₂)` (`cost`) has a minimizer on `controls M₁`.

The source's statement assumes (G) only, but its proof uses hypothesis (G-1): this affine form
with `g₁, g₂, g₃ ∈ C_c²([0, 1])`. Only the affine form is assumed here; on `[0, 1]` the functions
`g₁, g₂, g₃` it determines are twice continuously differentiable by (G).

Source: M. Garavello, E. Rossi and A. Sylla, "Differential Games for a Mixed ODE-PDE System",
arXiv:2412.12712, Section 2, Theorem 2.5 (i) and hypothesis (G-1), and its proof in
Section 3.2. -/
theorem_wanted exists_isMinOn_cost {P : Params} {γ : ℝ} (hP : P.Hypotheses γ)
    (hg : ∃ g₁ g₂ g₃ : ℝ → ℝ, ∀ ξ ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc 0 P.M₁, ∀ v ∈ Icc 0 P.M₂,
      P.g ξ u v = g₁ ξ + g₂ ξ * u + g₃ ξ * v)
    {κ θ : ℝ} (hκ : 0 < κ) (hθ : 0 < θ) {S₀ : L2} (hS₀ : 0 ≤ S₀) {I₀ : ℝ} (hI₀ : 0 ≤ I₀)
    {u₂ : ℝ → ℝ} (hu₂ : u₂ ∈ controls P.M₂) :
    ∃ u₁ ∈ controls P.M₁, IsMinOn (fun u => cost P κ θ S₀ I₀ u u₂) (controls P.M₁) u₁

/-- **Optimal reply of the second player** (Garavello, Rossi and Sylla, Theorem 2.5 (ii)). Under
hypotheses (α), (F) and (G) with flux constant `γ` (`Params.Hypotheses`), for a flux affine in the
controls, `g(ξ, u, v) = g₁(ξ) + g₂(ξ) u + g₃(ξ) v` on `[0, 1] × [0, M₁] × [0, M₂]`, constants
`κ, θ > 0` and an initial datum with `S₀ ≥ 0` and `I₀ ≥ 0`: for every `u₁ ∈ controls M₁`, the map
`u₂ ↦ 𝓕(S₀, I₀, u₁, u₂)` (`cost`) has a maximizer on `controls M₂`.

The source's statement assumes (G) only, but its proof uses hypothesis (G-1): this affine form
with `g₁, g₂, g₃ ∈ C_c²([0, 1])`. Only the affine form is assumed here; on `[0, 1]` the functions
`g₁, g₂, g₃` it determines are twice continuously differentiable by (G).

Source: M. Garavello, E. Rossi and A. Sylla, "Differential Games for a Mixed ODE-PDE System",
arXiv:2412.12712, Section 2, Theorem 2.5 (ii) and hypothesis (G-1), and its proof in
Section 3.2. -/
theorem_wanted exists_isMaxOn_cost {P : Params} {γ : ℝ} (hP : P.Hypotheses γ)
    (hg : ∃ g₁ g₂ g₃ : ℝ → ℝ, ∀ ξ ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc 0 P.M₁, ∀ v ∈ Icc 0 P.M₂,
      P.g ξ u v = g₁ ξ + g₂ ξ * u + g₃ ξ * v)
    {κ θ : ℝ} (hκ : 0 < κ) (hθ : 0 < θ) {S₀ : L2} (hS₀ : 0 ≤ S₀) {I₀ : ℝ} (hI₀ : 0 ≤ I₀)
    {u₁ : ℝ → ℝ} (hu₁ : u₁ ∈ controls P.M₁) :
    ∃ u₂ ∈ controls P.M₂, IsMaxOn (fun u => cost P κ θ S₀ I₀ u₁ u) (controls P.M₂) u₂

/-- **Dynamic programming principle for the lower value** (Garavello, Rossi and Sylla,
Theorem 2.9, (2.20)). Under hypotheses (α), (F) and (G) with flux constant `γ`
(`Params.Hypotheses`), for constants `κ, θ > 0`, an initial datum with `S₀ ≥ 0` and `I₀ ≥ 0`, and
`T > 0`, the lower value `V` (`lowerValue`) satisfies: `V(S₀, I₀)` is the infimum over `σ ∈ Γ`
of the supremum over `u₂` of
`∫₀ᵀ e^{-θt} ℓ(I(t), σ(u₂)(t), u₂(t)) dt + V(S(T), I(T)) e^{-θT}`, where `(S, I)` is the
solution (`solution`) for the controls `σ(u₂)`, `u₂` and the initial datum `(S₀, I₀)`. The
source states it for `S₀ ∈ L²((0, 1))`; the lower value is defined for nonnegative data.

Source: M. Garavello, E. Rossi and A. Sylla, "Differential Games for a Mixed ODE-PDE System",
arXiv:2412.12712, Section 2, Theorem 2.9, (2.20). -/
theorem_wanted lowerValue_eq {P : Params} {γ : ℝ} (hP : P.Hypotheses γ) {κ θ : ℝ} (hκ : 0 < κ)
    (hθ : 0 < θ) {S₀ : L2} (hS₀ : 0 ≤ S₀) {I₀ : ℝ} (hI₀ : 0 ≤ I₀) {T : ℝ} (hT : 0 < T) :
    lowerValue P κ θ S₀ I₀ =
      ⨅ σ : strategies P.M₁ P.M₂, ⨆ u₂ : controls P.M₂,
        ((∫ t in Ioo 0 T, exp (-(θ * t)) *
            runningCost P κ ((solution P (σ.1 u₂.1) u₂.1 S₀ I₀).2 t) (σ.1 u₂.1 t) (u₂.1 t)) +
          lowerValue P κ θ ((solution P (σ.1 u₂.1) u₂.1 S₀ I₀).1 T)
              ((solution P (σ.1 u₂.1) u₂.1 S₀ I₀).2 T) * exp (-(θ * T)))

/-- **Dynamic programming principle for the upper value** (Garavello, Rossi and Sylla,
Theorem 2.9, (2.21)). Under hypotheses (α), (F) and (G) with flux constant `γ`
(`Params.Hypotheses`), for constants `κ, θ > 0`, an initial datum with `S₀ ≥ 0` and `I₀ ≥ 0`, and
`T > 0`, the upper value `U` (`upperValue`) satisfies: `U(S₀, I₀)` is the supremum over `σ ∈ Δ`
of the infimum over `u₁` of
`∫₀ᵀ e^{-θt} ℓ(I(t), u₁(t), σ(u₁)(t)) dt + U(S(T), I(T)) e^{-θT}`, where `(S, I)` is the
solution (`solution`) for the controls `u₁`, `σ(u₁)` and the initial datum `(S₀, I₀)`. The
source states it for `S₀ ∈ L²((0, 1))`; the upper value is defined for nonnegative data.

Source: M. Garavello, E. Rossi and A. Sylla, "Differential Games for a Mixed ODE-PDE System",
arXiv:2412.12712, Section 2, Theorem 2.9, (2.21). -/
theorem_wanted upperValue_eq {P : Params} {γ : ℝ} (hP : P.Hypotheses γ) {κ θ : ℝ} (hκ : 0 < κ)
    (hθ : 0 < θ) {S₀ : L2} (hS₀ : 0 ≤ S₀) {I₀ : ℝ} (hI₀ : 0 ≤ I₀) {T : ℝ} (hT : 0 < T) :
    upperValue P κ θ S₀ I₀ =
      ⨆ σ : strategies P.M₂ P.M₁, ⨅ u₁ : controls P.M₁,
        ((∫ t in Ioo 0 T, exp (-(θ * t)) *
            runningCost P κ ((solution P u₁.1 (σ.1 u₁.1) S₀ I₀).2 t) (u₁.1 t) (σ.1 u₁.1 t)) +
          upperValue P κ θ ((solution P u₁.1 (σ.1 u₁.1) S₀ I₀).1 T)
              ((solution P u₁.1 (σ.1 u₁.1) S₀ I₀).2 T) * exp (-(θ * T)))

/-- **The lower value solves the lower Hamilton–Jacobi–Isaacs equation** (Garavello, Rossi and
Sylla, Theorem 2.11 (i)). Under hypotheses (α), (F) and (G) with flux constant `γ`
(`Params.Hypotheses`) and for constants `κ, θ > 0`, the lower value `V` (`lowerValue`) is a
viscosity solution (`IsViscositySolution`) of `θ W + 𝓗₋(Y, ∇W) = 0` on the nonnegative states of
`H¹((0, 1)) × ℝ`, with the lower Hamiltonian `𝓗₋` (`lowerHamiltonian`).

Source: M. Garavello, E. Rossi and A. Sylla, "Differential Games for a Mixed ODE-PDE System",
arXiv:2412.12712, Section 2, Theorem 2.11 (i). -/
theorem_wanted isViscositySolution_lowerValue {P : Params} {γ : ℝ} (hP : P.Hypotheses γ)
    {κ θ : ℝ} (hκ : 0 < κ) (hθ : 0 < θ) :
    IsViscositySolution θ (lowerHamiltonian P κ) (lowerValue P κ θ)

/-- **The upper value solves the upper Hamilton–Jacobi–Isaacs equation** (Garavello, Rossi and
Sylla, Theorem 2.11 (ii)). Under hypotheses (α), (F) and (G) with flux constant `γ`
(`Params.Hypotheses`) and for constants `κ, θ > 0`, the upper value `U` (`upperValue`) is a
viscosity solution (`IsViscositySolution`) of `θ W + 𝓗⁺(Y, ∇W) = 0` on the nonnegative states of
`H¹((0, 1)) × ℝ`, with the upper Hamiltonian `𝓗⁺` (`upperHamiltonian`).

Source: M. Garavello, E. Rossi and A. Sylla, "Differential Games for a Mixed ODE-PDE System",
arXiv:2412.12712, Section 2, Theorem 2.11 (ii). -/
theorem_wanted isViscositySolution_upperValue {P : Params} {γ : ℝ} (hP : P.Hypotheses γ)
    {κ θ : ℝ} (hκ : 0 < κ) (hθ : 0 < θ) :
    IsViscositySolution θ (upperHamiltonian P κ) (upperValue P κ θ)

end WantedExt.Biology.Epidemiology.HesitancySIRGameWanted
