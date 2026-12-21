/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Two-dose SVEIR measles model

The state space and parameters of the two-dose SVEIR model, admissible parameters, the
feasible region, the vector field, the disease-free state, the next-generation matrices and the
reproduction number, and the normalized sensitivity index.
-/

@[expose] public section

namespace WantedExt.Biology.TwoDoseMeaslesThresholdWanted

open Filter Topology

/-- Coordinates `(S, V₁, V₂, E, I)`, with the sup norm. -/
abbrev State := Fin 5 → ℝ

/-- Parameters `N, μ, η, ρ, σ, ω, β, α, γ, δ` of the two-dose SVEIR model: population size,
birth and death rate, first-dose rate, waning of first-dose protection, second-dose rate,
second-dose transfer to immunity, and the transmission, progression, recovery and disease-death
rates. -/
structure Params where
  N : ℝ
  μ : ℝ
  η : ℝ
  ρ : ℝ
  σ : ℝ
  ω : ℝ
  β : ℝ
  α : ℝ
  γ : ℝ
  δ : ℝ

namespace Params

/-- The standing assumptions `N, μ, η, σ, ω, β, α, γ > 0` and `ρ, δ ≥ 0`. -/
structure Admissible (P : Params) : Prop where
  N_pos : 0 < P.N
  μ_pos : 0 < P.μ
  η_pos : 0 < P.η
  ρ_nonneg : 0 ≤ P.ρ
  σ_pos : 0 < P.σ
  ω_pos : 0 < P.ω
  β_pos : 0 < P.β
  α_pos : 0 < P.α
  γ_pos : 0 < P.γ
  δ_nonneg : 0 ≤ P.δ

/-- The closed feasible region `{x = (S, V₁, V₂, E, I) : 0 ≤ xᵢ for all i, S + V₁ + V₂ + E + I ≤ N}`
of the five-compartment subsystem. -/
def feasible (P : Params) : Set State :=
  {x | (∀ i, 0 ≤ x i) ∧ x 0 + x 1 + x 2 + x 3 + x 4 ≤ P.N}

/-- The vector field `S' = μN − βSI − (η+μ)S + ρV₁`, `V₁' = ηS − (ρ+σ+μ)V₁`,
`V₂' = σV₁ − (ω+μ)V₂`, `E' = βSI − (α+μ)E`, `I' = αE − (γ+δ+μ)I`; recovery is decoupled. -/
noncomputable def field (P : Params) (x : State) : State :=
  ![P.μ * P.N - P.β * x 0 * x 4 - (P.η + P.μ) * x 0 + P.ρ * x 1,
    P.η * x 0 - (P.ρ + P.σ + P.μ) * x 1,
    P.σ * x 1 - (P.ω + P.μ) * x 2,
    P.β * x 0 * x 4 - (P.α + P.μ) * x 3,
    P.α * x 3 - (P.γ + P.δ + P.μ) * x 4]

/-- The denominator `D = (η+μ)(ρ+σ+μ) − ρη` of the disease-free equilibrium. -/
noncomputable def D (P : Params) : ℝ :=
  (P.η + P.μ) * (P.ρ + P.σ + P.μ) - P.ρ * P.η

/-- The disease-free state `(μN(ρ+σ+μ)/D, μηN/D, μησN/((ω+μ)D), 0, 0)`. -/
noncomputable def diseaseFree (P : Params) : State :=
  ![P.μ * P.N * (P.ρ + P.σ + P.μ) / P.D,
    P.μ * P.η * P.N / P.D,
    P.μ * P.η * P.σ * P.N / ((P.ω + P.μ) * P.D), 0, 0]

/-- New-infection matrix `[[0, βS⁰], [0, 0]]` in the order `(E, I)`, where `S⁰` is the
susceptible coordinate of the disease-free state. -/
noncomputable def F (P : Params) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, P.β * P.diseaseFree 0; 0, 0]

/-- Transition matrix `[[α+μ, 0], [−α, γ+δ+μ]]` in the order `(E, I)`. -/
noncomputable def V (P : Params) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![P.α + P.μ, 0; -P.α, P.γ + P.δ + P.μ]

/-- The library's spectral-radius reproduction number for this model. -/
noncomputable def R0 (P : Params) : ℝ :=
  MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0 P.F P.V

/-- Normalized sensitivity of `R₀` along a parameter variation. -/
noncomputable def sensitivityIndex (P : Params) (p : ℝ) (vary : ℝ → Params) : ℝ :=
  p / P.R0 * deriv (fun q => (vary q).R0) p

end Params

end WantedExt.Biology.TwoDoseMeaslesThresholdWanted
