/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Traveling waves of the lattice SVIR epidemic model

Zhang and Liu study a discrete diffusive susceptible-vaccinated-infectious-removed epidemic model
with bilinear incidence. When its basic reproduction number is greater than one, traveling waves
connect the disease-free equilibrium to the endemic equilibrium at every speed strictly above a
critical speed.

Source: R. Zhang and S. Liu, "Wave propagation for a discrete diffusive vaccination epidemic model
with bilinear incidence", *Journal of Applied Analysis & Computation* 13(2) (2023), 715–733,
https://doi.org/10.11948/20220040. Preprint: arXiv:2203.08369v1, Sections 2–5, especially Lemma 2.1,
Section 3, Lemmas 4.1–4.3, and Theorem 5.1, https://doi.org/10.48550/arXiv.2203.08369. The statement
below follows the arXiv version's unit motilities for susceptible and vaccinated individuals; the
published version generalizes these and the infective motility to three positive coefficients.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.LatticeSVIRTravelingWaveWanted

open Filter Topology

/-- Parameters of the lattice SVIR model (1.3) of Zhang and Liu. -/
structure Params where
  /-- Constant recruitment rate. -/
  Λ : ℝ
  /-- Vaccination rate of susceptible individuals. -/
  α : ℝ
  /-- Rate at which vaccinated individuals become fully immune. -/
  γ₁ : ℝ
  /-- Transmission rate to susceptible individuals. -/
  β₁ : ℝ
  /-- Transmission rate to vaccinated individuals. -/
  β₂ : ℝ
  /-- Recovery rate of infectious individuals. -/
  γ : ℝ
  /-- Natural death rate. -/
  μ : ℝ
  /-- Motility of infectious individuals relative to the normalized motility of the other
  classes. -/
  d : ℝ

/-- The biological parameter assumptions of the lattice SVIR model: recruitment, all transition
and transmission rates, and infective motility are positive. -/
def Params.Admissible (P : Params) : Prop :=
  0 < P.Λ ∧ 0 < P.α ∧ 0 < P.γ₁ ∧ 0 < P.β₁ ∧ 0 < P.β₂ ∧ 0 < P.γ ∧ 0 < P.μ ∧ 0 < P.d

/-- A susceptible-vaccinated-infectious state. -/
structure State where
  /-- Susceptible density. -/
  S : ℝ
  /-- Vaccinated density. -/
  V : ℝ
  /-- Infectious density. -/
  I : ℝ

/-- The susceptible component `S₀ = Λ / (α + μ)` of the disease-free equilibrium. -/
noncomputable def Params.diseaseFreeS (P : Params) : ℝ := P.Λ / (P.α + P.μ)

/-- The vaccinated component `V₀ = Λ α / ((α + μ)(γ₁ + μ))` of the disease-free equilibrium. -/
noncomputable def Params.diseaseFreeV (P : Params) : ℝ :=
  P.Λ * P.α / ((P.α + P.μ) * (P.γ₁ + P.μ))

/-- The basic reproduction number `R₀ = (β₁ S₀ + β₂ V₀) / (γ + μ)`, equation (2.2) of
Zhang and Liu's arXiv v1 preprint. -/
noncomputable def Params.reproductionNumber (P : Params) : ℝ :=
  (P.β₁ * P.diseaseFreeS + P.β₂ * P.diseaseFreeV) / (P.γ + P.μ)

/-- The nearest-neighbor lattice Laplacian `f(ξ + 1) - 2 f(ξ) + f(ξ - 1)`. -/
def latticeLaplacian (f : ℝ → ℝ) (ξ : ℝ) : ℝ := f (ξ + 1) - 2 * f ξ + f (ξ - 1)

/-- The characteristic function
`Δ(r,c) = d(e^r + e⁻ʳ - 2) - cr + β₁S₀ + β₂V₀ - (γ + μ)` from equation (2.9) of
Zhang and Liu's arXiv v1 preprint. -/
noncomputable def Params.characteristic (P : Params) (r c : ℝ) : ℝ :=
  P.d * (Real.exp r + Real.exp (-r) - 2) - c * r +
    P.β₁ * P.diseaseFreeS + P.β₂ * P.diseaseFreeV - (P.γ + P.μ)

/-- A positive endemic equilibrium of the spatially homogeneous SVIR system (2.1), satisfying
equations (2.3) of Zhang and Liu's arXiv v1 preprint. -/
def Params.IsEndemicEquilibrium (P : Params) (E : State) : Prop :=
  0 < E.S ∧ 0 < E.V ∧ 0 < E.I ∧
    P.Λ - P.β₁ * E.S * E.I - (P.α + P.μ) * E.S = 0 ∧
    P.α * E.S - P.β₂ * E.V * E.I - (P.γ₁ + P.μ) * E.V = 0 ∧
    P.β₁ * E.S * E.I + P.β₂ * E.V * E.I - (P.γ + P.μ) * E.I = 0

/-- A traveling-wave profile with positive speed `c` for the lattice SVIR system (1.3) in
Zhang and Liu's arXiv v1 preprint. At every profile coordinate `ξ`, the functions `S'`, `V'`,
and `I'` are the derivatives of `S`, `V`, and `I`, and the profiles satisfy (2.4) there:
`c S' = L S + Λ - β₁ S I - (α + μ) S`,
`c V' = L V + α S - β₂ V I - (γ₁ + μ) V`, and
`c I' = d L I + β₁ S I + β₂ V I - (γ + μ) I`, where
`L f(ξ) = f(ξ + 1) - 2 f(ξ) + f(ξ - 1)`.
Everywhere `S` and `V` are positive and strictly below the disease-free values `S₀` and `V₀`,
and `I` is positive. As `ξ → -∞`, `(S, V, I)` tends to `(S₀, V₀, 0)`; as `ξ → +∞`, it
tends to the state `E = (S∗, V∗, I∗)`. The infectious profile is bounded above, and for some
`ε > 0`, eventually `ε ≤ I`. -/
def Params.IsTravelingWave (P : Params) (c : ℝ) (E : State)
    (S V I S' V' I' : ℝ → ℝ) : Prop :=
  0 < c ∧
  (∀ ξ, HasDerivAt S (S' ξ) ξ ∧ HasDerivAt V (V' ξ) ξ ∧ HasDerivAt I (I' ξ) ξ) ∧
  (∀ ξ,
    c * S' ξ = latticeLaplacian S ξ + P.Λ - P.β₁ * S ξ * I ξ - (P.α + P.μ) * S ξ ∧
    c * V' ξ = latticeLaplacian V ξ + P.α * S ξ - P.β₂ * V ξ * I ξ -
      (P.γ₁ + P.μ) * V ξ ∧
    c * I' ξ = P.d * latticeLaplacian I ξ + P.β₁ * S ξ * I ξ +
      P.β₂ * V ξ * I ξ - (P.γ + P.μ) * I ξ) ∧
  (∀ ξ, 0 < S ξ ∧ S ξ < P.diseaseFreeS ∧
    0 < V ξ ∧ V ξ < P.diseaseFreeV ∧ 0 < I ξ) ∧
  Tendsto S atBot (𝓝 P.diseaseFreeS) ∧
  Tendsto V atBot (𝓝 P.diseaseFreeV) ∧
  Tendsto I atBot (𝓝 0) ∧
  Tendsto S atTop (𝓝 E.S) ∧ Tendsto V atTop (𝓝 E.V) ∧ Tendsto I atTop (𝓝 E.I) ∧
  (∃ M : ℝ, ∀ ξ, I ξ ≤ M) ∧
  ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ ξ in atTop, ε ≤ I ξ

/-- **Traveling waves of the lattice SVIR model with bilinear incidence.** For positive biological
parameters with basic reproduction number `R₀ > 1`, there is a critical speed `c∗ > 0`
characterized by a positive double root `r∗` of the characteristic function. For every
`c > c∗`, the lattice system has a traveling
wave from the disease-free equilibrium to a positive endemic equilibrium. Its susceptible and
vaccinated profiles are positive and stay strictly below their disease-free values; its infectious
profile is positive, bounded, and uniformly persistent at `+∞`.

Source: R. Zhang and S. Liu, "Wave propagation for a discrete diffusive vaccination epidemic model
with bilinear incidence", arXiv:2203.08369v1, Lemma 2.1, Section 3, Lemmas 4.1–4.3 and Theorem 5.1,
https://doi.org/10.48550/arXiv.2203.08369. Published in *Journal of Applied Analysis & Computation*
13(2) (2023), 715–733, https://doi.org/10.11948/20220040; the published result's three positive
motility coefficients specialize here to `d₁ = d₂ = 1` and `d₃ = d`. -/
public theorem_wanted exists_travelingWave (P : Params) (hP : P.Admissible)
    (hR₀ : 1 < P.reproductionNumber) :
    ∃ cStar rStar : ℝ, 0 < cStar ∧ 0 < rStar ∧
      P.characteristic rStar cStar = 0 ∧
      HasDerivAt (fun r => P.characteristic r cStar) 0 rStar ∧
      ∀ c : ℝ, cStar < c →
        ∃ (E : State) (S V I S' V' I' : ℝ → ℝ),
          P.IsEndemicEquilibrium E ∧ P.IsTravelingWave c E S V I S' V' I'

end WantedExt.Biology.Epidemiology.LatticeSVIRTravelingWaveWanted
