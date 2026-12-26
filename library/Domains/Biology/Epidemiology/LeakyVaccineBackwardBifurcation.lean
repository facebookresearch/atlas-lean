/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import MathlibExt.LinearAlgebra.Matrix.MetzlerGershgorin
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Reproduction number and backward bifurcation of a leaky-vaccine COVID-19 model

Tegegn and Terefe (arXiv:2311.18369v3, Eq. (11)) split a population into susceptible `S`,
vaccinated `V`, unvaccinated asymptomatic `A` and symptomatic `I`, vaccinated asymptomatic `A₁`
and symptomatic `I₁`, isolated `Q` and recovered `R`. Infection occurs at the force
`λ = β (I + ν A + ν₁ A₁ + κ I₁) / N`, vaccinated individuals are infected at rate `(1 - ρ) λ`,
and recovered individuals leave `R` at rate `ω`, the part `φ` to `S` and the rest to `V`.
States are functions `Fin 4 ⊕ Fin 4 → ℝ` ordered `(A, I, A₁, I₁ | S, V, Q, R)`: the four
transmitting classes first, then the others (`Q` does not transmit).

## Main definitions

* `Params`, `Params.Valid`, `Params.k₁`, …, `Params.k₅`: the parameters, their admissible
  ranges (including `0 ≤ φ ≤ ω`) and the exit rates of `A`, `I`, `A₁`, `I₁`, `Q`.
* `totalPopulation`, `infectiousLoad`, `forceOfInfection`, `field`: the model.
* `dfe`, `reproductionNumber`: the disease-free equilibrium and `R₀`.
* `newInfectionShares`, `infectivity`, `newInfections`, `transitions`, `couplingBlock`,
  `uninfectedBlock`, `dfeJacobian`: the next-generation matrices `F`, `V` and the Jacobian
  `[[F - V, 0], [C, D]]` at the disease-free equilibrium.
* `unvaccinatedInfectiousness`, `isolationShare`, `recoveryShare`, `infectedResidence`,
  `endemicForce`, `endemicSusceptible`, `endemicState`: the closed-form endemic state used for
  `ρ = 1`, `ω = 0`.
* `bistableParams`, `lowerEndemicState`, `upperEndemicState`: admissible parameters with
  `ρ = 3/4` and two endemic equilibria.

## Main results

Except for `sum_field` and the results about `bistableParams`, the results below assume
admissible parameters (`Params.Valid`).

* `field_dfe`, `totalPopulation_dfe`: the disease-free state is an equilibrium with `N = Λ / μ`.
* `sum_field`, `totalPopulation_le`: `N' = Λ - μ N - δ (I + Q) - δ₁ I₁`, so along a solution on
  `[0, ∞)` whose `I`, `I₁`, `Q` entries stay nonnegative,
  `N(t) ≤ Λ/μ + (N(0) - Λ/μ) e^{-μ t}`.
* `reproductionNumber_eq_R0`: `R₀` is the spectral radius of `F V⁻¹`.
* `hasFDerivAt_field_dfe`, `isHurwitz_dfeJacobian_iff`: `dfeJacobian` is the Jacobian of the
  field at the disease-free state, and all its eigenvalues have negative real part iff
  `R₀ < 1`.
* `globalSolution_decay_of_reproductionNumber_lt_one`: if `R₀ < 1`, every solution defined on
  `[0, ∞)` that starts close enough to the disease-free state converges to it exponentially.
* `exists_re_pos_of_one_lt_reproductionNumber`: if `R₀ > 1`, the Jacobian at the disease-free
  state has an eigenvalue with positive real part.
* `one_lt_reproductionNumber_of_perfect`: if `ρ = 1`, every nonnegative equilibrium with
  positive infectious load has `R₀ > 1`, whatever `0 ≤ φ ≤ ω`.
* `field_endemicState`, `eq_endemicState`, `exists_endemic_iff`: if `ρ = 1` and `ω = 0`, a
  nonnegative equilibrium with positive infectious load exists iff `R₀ > 1`, and it is then
  `endemicState`.
* `endemicState_infected_lt`: if `ρ = 1`, `η < 1`, `σ > 0` and `R₀ > 1`, the `I` entry of
  `endemicState` is smaller than at `σ = 0`.
* `reproductionNumber_bistableParams`, `field_lowerEndemicState`, `field_upperEndemicState`,
  `exists_two_endemic_of_reproductionNumber_lt_one`: for `bistableParams` (`ρ = 3/4`,
  `R₀ = 1613/2196 < 1`) the states `lowerEndemicState` and `upperEndemicState`, with forces of
  infection `1/4` and `2`, are two distinct equilibria with all entries positive.

Positive invariance with global existence is proved in
`Domains.Biology.Epidemiology.LeakyVaccineExistsUniqueSolution`, and the backward
bifurcation of the `bistableParams` family at `R₀ = 1` is proved in
`Domains.Biology.Epidemiology.LeakyVaccineBackwardBifurcationBackwardBifurcationBistableParams`.
The source's global stability theorem for `ρ = 1`, `ω = 0` is not formalized.
-/

@[expose] public section

open Matrix Filter Topology
open scoped ENNReal NNReal

namespace Domains.Biology.Epidemiology.LeakyVaccineBackwardBifurcation

open MathlibExt.Biology.Epidemiology.NextGenerationMatrix

/-! ### The model -/

/-- **Parameters of the leaky-vaccine model.** Recruitment `Λ`, natural death `μ`, vaccination
`σ`, vaccine efficacy `ρ`, immunity loss `ω` with the part `φ` that returns to `S`
(the source's `\varphi`), transmission `β`, relative infectiousness `ν`, `ν₁`, `κ` of `A`,
`A₁`, `I₁`, asymptomatic fractions `η` (unvaccinated) and `ϕ` (vaccinated, the source's `\phi`),
isolation rates `θ`, `θ₁`, `ε`, `ε₁` from `A`, `A₁`, `I`, `I₁`, recovery rates `γ₁, …, γ₅` from
`A`, `I`, `Q`, `A₁`, `I₁`, and disease death rates `δ` (from `I` and `Q`) and `δ₁` (from `I₁`).

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Section 2, Eq. (11) and Table 1. -/
structure Params where
  /-- The recruitment rate `Λ`. -/
  Λ : ℝ
  /-- The natural death rate `μ`. -/
  μ : ℝ
  /-- The vaccination rate `σ`. -/
  σ : ℝ
  /-- The vaccine efficacy `ρ`. -/
  ρ : ℝ
  /-- The rate `ω` of leaving the recovered class. -/
  ω : ℝ
  /-- The part `φ` of `ω` that returns to `S`; the rest `ω - φ` goes to `V`. -/
  φ : ℝ
  /-- The transmission rate `β`. -/
  β : ℝ
  /-- The relative infectiousness `ν` of `A`. -/
  ν : ℝ
  /-- The relative infectiousness `ν₁` of `A₁`. -/
  ν₁ : ℝ
  /-- The relative infectiousness `κ` of `I₁`. -/
  κ : ℝ
  /-- The asymptomatic fraction `η` of unvaccinated infections. -/
  η : ℝ
  /-- The asymptomatic fraction `ϕ` of vaccinated infections. -/
  ϕ : ℝ
  /-- The isolation rate `θ` from `A`. -/
  θ : ℝ
  /-- The isolation rate `θ₁` from `A₁`. -/
  θ₁ : ℝ
  /-- The isolation rate `ε` from `I`. -/
  ε : ℝ
  /-- The isolation rate `ε₁` from `I₁`. -/
  ε₁ : ℝ
  /-- The recovery rate `γ₁` from `A`. -/
  γ₁ : ℝ
  /-- The recovery rate `γ₂` from `I`. -/
  γ₂ : ℝ
  /-- The recovery rate `γ₃` from `Q`. -/
  γ₃ : ℝ
  /-- The recovery rate `γ₄` from `A₁`. -/
  γ₄ : ℝ
  /-- The recovery rate `γ₅` from `I₁`. -/
  γ₅ : ℝ
  /-- The disease death rate `δ` from `I` and `Q`. -/
  δ : ℝ
  /-- The disease death rate `δ₁` from `I₁`. -/
  δ₁ : ℝ

namespace Params

/-- **Admissible parameters of the leaky-vaccine model.**
`Λ, μ > 0`, `0 ≤ ρ, η, ϕ ≤ 1`, `0 ≤ φ ≤ ω`, and every other
rate and modification parameter nonnegative.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Section 2, Table 1 (`φ` is the part of `ω`
returning to `S`). -/
structure Valid (P : Params) : Prop where
  /-- `Λ > 0`. -/
  Λ_pos : 0 < P.Λ
  /-- `μ > 0`. -/
  μ_pos : 0 < P.μ
  /-- `σ ≥ 0`. -/
  σ_nonneg : 0 ≤ P.σ
  /-- `ρ ≥ 0`. -/
  ρ_nonneg : 0 ≤ P.ρ
  /-- `ρ ≤ 1`. -/
  ρ_le_one : P.ρ ≤ 1
  /-- `φ ≥ 0`. -/
  φ_nonneg : 0 ≤ P.φ
  /-- `φ ≤ ω`. -/
  φ_le_ω : P.φ ≤ P.ω
  /-- `β ≥ 0`. -/
  β_nonneg : 0 ≤ P.β
  /-- `ν ≥ 0`. -/
  ν_nonneg : 0 ≤ P.ν
  /-- `ν₁ ≥ 0`. -/
  ν₁_nonneg : 0 ≤ P.ν₁
  /-- `κ ≥ 0`. -/
  κ_nonneg : 0 ≤ P.κ
  /-- `η ≥ 0`. -/
  η_nonneg : 0 ≤ P.η
  /-- `η ≤ 1`. -/
  η_le_one : P.η ≤ 1
  /-- `ϕ ≥ 0`. -/
  ϕ_nonneg : 0 ≤ P.ϕ
  /-- `ϕ ≤ 1`. -/
  ϕ_le_one : P.ϕ ≤ 1
  /-- `θ ≥ 0`. -/
  θ_nonneg : 0 ≤ P.θ
  /-- `θ₁ ≥ 0`. -/
  θ₁_nonneg : 0 ≤ P.θ₁
  /-- `ε ≥ 0`. -/
  ε_nonneg : 0 ≤ P.ε
  /-- `ε₁ ≥ 0`. -/
  ε₁_nonneg : 0 ≤ P.ε₁
  /-- `γ₁ ≥ 0`. -/
  γ₁_nonneg : 0 ≤ P.γ₁
  /-- `γ₂ ≥ 0`. -/
  γ₂_nonneg : 0 ≤ P.γ₂
  /-- `γ₃ ≥ 0`. -/
  γ₃_nonneg : 0 ≤ P.γ₃
  /-- `γ₄ ≥ 0`. -/
  γ₄_nonneg : 0 ≤ P.γ₄
  /-- `γ₅ ≥ 0`. -/
  γ₅_nonneg : 0 ≤ P.γ₅
  /-- `δ ≥ 0`. -/
  δ_nonneg : 0 ≤ P.δ
  /-- `δ₁ ≥ 0`. -/
  δ₁_nonneg : 0 ≤ P.δ₁

/-- **Exit rate from `A`.** `k₁ = θ + γ₁ + μ`.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Section 3, the constants after Eq. (16). -/
def k₁ (P : Params) : ℝ := P.θ + P.γ₁ + P.μ

/-- **Exit rate from `I`.** `k₂ = ε + γ₂ + δ + μ`.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Section 3, the constants after Eq. (16). -/
def k₂ (P : Params) : ℝ := P.ε + P.γ₂ + P.δ + P.μ

/-- **Exit rate from `A₁`.** `k₃ = θ₁ + γ₄ + μ`.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Section 3, the constants after Eq. (16). -/
def k₃ (P : Params) : ℝ := P.θ₁ + P.γ₄ + P.μ

/-- **Exit rate from `I₁`.** `k₄ = ε₁ + γ₅ + δ₁ + μ`.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Section 3, the constants after Eq. (16). -/
def k₄ (P : Params) : ℝ := P.ε₁ + P.γ₅ + P.δ₁ + P.μ

/-- **Exit rate from `Q`.** `k₅ = γ₃ + δ + μ`.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Section 3, the constants after Eq. (21). -/
def k₅ (P : Params) : ℝ := P.γ₃ + P.δ + P.μ

end Params

open Params

variable {P : Params}

/-- **Total population.** `N = S + V + A + I + A₁ + I₁ + Q + R`, the sum of all eight entries
of a state `(A, I, A₁, I₁ | S, V, Q, R)`.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Section 2, Eq. (1). -/
def totalPopulation (x : Fin 4 ⊕ Fin 4 → ℝ) : ℝ := ∑ i, x i

/-- **Infectious load.** `I + ν A + ν₁ A₁ + κ I₁` at a state `(A, I, A₁, I₁ | S, V, Q, R)`.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Section 2, Eq. (2). -/
def infectiousLoad (P : Params) (x : Fin 4 ⊕ Fin 4 → ℝ) : ℝ :=
  x (.inl 1) + P.ν * x (.inl 0) + P.ν₁ * x (.inl 2) + P.κ * x (.inl 3)

/-- **Force of infection.** `λ = β (I + ν A + ν₁ A₁ + κ I₁) / N` (with Lean's `a / 0 = 0`).

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Section 2, Eq. (2). -/
noncomputable def forceOfInfection (P : Params) (x : Fin 4 ⊕ Fin 4 → ℝ) : ℝ :=
  P.β * infectiousLoad P x / totalPopulation x

/-- **The vector field of the model.** On states `(A, I, A₁, I₁ | S, V, Q, R)`, with
`λ = forceOfInfection P x`:
`A' = η λ S - k₁ A`, `I' = (1 - η) λ S - k₂ I`, `A₁' = ϕ (1 - ρ) λ V - k₃ A₁`,
`I₁' = (1 - ϕ) (1 - ρ) λ V - k₄ I₁`, `S' = Λ - (λ + σ + μ) S + φ R`,
`V' = σ S - ((1 - ρ) λ + μ) V + (ω - φ) R`, `Q' = θ A + θ₁ A₁ + ε I + ε₁ I₁ - k₅ Q` and
`R' = γ₁ A + γ₂ I + γ₃ Q + γ₄ A₁ + γ₅ I₁ - (ω + μ) R`.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Section 2, Eq. (11). -/
noncomputable def field (P : Params) (x : Fin 4 ⊕ Fin 4 → ℝ) : Fin 4 ⊕ Fin 4 → ℝ :=
  Sum.elim
    ![P.η * forceOfInfection P x * x (.inr 0) - P.k₁ * x (.inl 0),
      (1 - P.η) * forceOfInfection P x * x (.inr 0) - P.k₂ * x (.inl 1),
      P.ϕ * (1 - P.ρ) * forceOfInfection P x * x (.inr 1) - P.k₃ * x (.inl 2),
      (1 - P.ϕ) * (1 - P.ρ) * forceOfInfection P x * x (.inr 1) - P.k₄ * x (.inl 3)]
    ![P.Λ - (forceOfInfection P x + P.σ + P.μ) * x (.inr 0) + P.φ * x (.inr 3),
      P.σ * x (.inr 0) - ((1 - P.ρ) * forceOfInfection P x + P.μ) * x (.inr 1) +
        (P.ω - P.φ) * x (.inr 3),
      P.θ * x (.inl 0) + P.θ₁ * x (.inl 2) + P.ε * x (.inl 1) + P.ε₁ * x (.inl 3) -
        P.k₅ * x (.inr 2),
      P.γ₁ * x (.inl 0) + P.γ₂ * x (.inl 1) + P.γ₃ * x (.inr 2) + P.γ₄ * x (.inl 2) +
        P.γ₅ * x (.inl 3) - (P.ω + P.μ) * x (.inr 3)]

/-- **The disease-free equilibrium.** `S⁰ = Λ / (σ + μ)`, `V⁰ = σ Λ / (μ (σ + μ))` and every
other entry `0`.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Section 3, Eq. (14). -/
noncomputable def dfe (P : Params) : Fin 4 ⊕ Fin 4 → ℝ :=
  Sum.elim 0 ![P.Λ / (P.σ + P.μ), P.σ * P.Λ / (P.μ * (P.σ + P.μ)), 0, 0]

/-- **The reproduction number.** `R₀ = R_A + R_I + R_{A₁} + R_{I₁}` with
`R_A = ν η β μ / ((σ + μ) k₁)`, `R_I = (1 - η) β μ / ((σ + μ) k₂)`,
`R_{A₁} = ν₁ ϕ (1 - ρ) β σ / ((σ + μ) k₃)` and
`R_{I₁} = κ (1 - ϕ) (1 - ρ) β σ / ((σ + μ) k₄)`.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Section 3, Eq. (16). -/
noncomputable def reproductionNumber (P : Params) : ℝ :=
  P.ν * P.η * P.β * P.μ / ((P.σ + P.μ) * P.k₁) +
    (1 - P.η) * P.β * P.μ / ((P.σ + P.μ) * P.k₂) +
    P.ν₁ * P.ϕ * (1 - P.ρ) * P.β * P.σ / ((P.σ + P.μ) * P.k₃) +
    P.κ * (1 - P.ϕ) * (1 - P.ρ) * P.β * P.σ / ((P.σ + P.μ) * P.k₄)

/-! ### Equilibrium and population balance -/

/-- **Population at the disease-free state.** For admissible parameters,
`N(E₀) = Λ / μ`.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Section 3, Eq. (14). -/
theorem totalPopulation_dfe (hP : P.Valid) : totalPopulation (dfe P) = P.Λ / P.μ := by
  have hμ := hP.μ_pos.ne'
  have hσμ : P.σ + P.μ ≠ 0 := (add_pos_of_nonneg_of_pos hP.σ_nonneg hP.μ_pos).ne'
  simp [totalPopulation, dfe, Fintype.sum_sum_type, Fin.sum_univ_four]
  field_simp
  ring

/-- **Disease-free equilibrium of the leaky-vaccine model, as a statement.**
For admissible parameters,
`field P (dfe P) = 0`.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Section 3, Eq. (14). -/
theorem field_dfe (hP : P.Valid) : field P (dfe P) = 0 := by
  have hμ := hP.μ_pos.ne'
  have hσμ : P.σ + P.μ ≠ 0 := (add_pos_of_nonneg_of_pos hP.σ_nonneg hP.μ_pos).ne'
  have hload : infectiousLoad P (dfe P) = 0 := by simp [infectiousLoad, dfe]
  have hf : forceOfInfection P (dfe P) = 0 := by simp [forceOfInfection, hload]
  funext i
  rcases i with i | i <;> fin_cases i <;> simp only [field, hf] <;> simp [dfe] <;> field_simp <;>
    ring

/-- **Population balance.** For every state, the entries of the field sum to
`Λ - μ N - δ (I + Q) - δ₁ I₁`.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Appendix A, Eq. (A.5). -/
theorem sum_field (P : Params) (x : Fin 4 ⊕ Fin 4 → ℝ) :
    ∑ i, field P x i = P.Λ - P.μ * totalPopulation x - P.δ * (x (.inl 1) + x (.inr 2)) -
      P.δ₁ * x (.inl 3) := by
  simp [field, totalPopulation, Fintype.sum_sum_type, Fin.sum_univ_four, Params.k₁, Params.k₂,
    Params.k₃, Params.k₄, Params.k₅]
  ring


private theorem k_pos (hP : P.Valid) :
    0 < P.k₁ ∧ 0 < P.k₂ ∧ 0 < P.k₃ ∧ 0 < P.k₄ ∧ 0 < P.k₅ := by
  have h := hP.μ_pos
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Params.k₁, Params.k₂, Params.k₃, Params.k₄,
    Params.k₅] <;>
    linarith [hP.θ_nonneg, hP.γ₁_nonneg, hP.ε_nonneg, hP.γ₂_nonneg, hP.δ_nonneg, hP.θ₁_nonneg,
      hP.γ₄_nonneg, hP.ε₁_nonneg, hP.γ₅_nonneg, hP.δ₁_nonneg, hP.γ₃_nonneg]

/-- **Population bound.** For admissible parameters and a solution on `[0, ∞)` whose `I`,
`I₁` and `Q` entries stay nonnegative, `N(t) ≤ Λ/μ + (N(0) - Λ/μ) e^{-μ t}` for `t ≥ 0`.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Appendix A, Eqs. (A.5) and (A.6). -/
theorem totalPopulation_le (hP : P.Valid) {x : ℝ → Fin 4 ⊕ Fin 4 → ℝ}
    (hx : ∀ t, 0 ≤ t → HasDerivAt x (field P (x t)) t)
    (hnn : ∀ t, 0 ≤ t → 0 ≤ x t (.inl 1) ∧ 0 ≤ x t (.inl 3) ∧ 0 ≤ x t (.inr 2))
    {t : ℝ} (ht : 0 ≤ t) :
    totalPopulation (x t) ≤
      P.Λ / P.μ + (totalPopulation (x 0) - P.Λ / P.μ) * Real.exp (-(P.μ * t)) := by
  have hμ := hP.μ_pos
  set g : ℝ → ℝ := fun s => (totalPopulation (x s) - P.Λ / P.μ) * Real.exp (P.μ * s) with hg
  have hN : ∀ s, 0 ≤ s → HasDerivAt (fun r => totalPopulation (x r)) (∑ i, field P (x s) i) s :=
    fun s hs => by
      unfold totalPopulation
      exact HasDerivAt.fun_sum fun i _ => hasDerivAt_pi.1 (hx s hs) i
  have hgd : ∀ s, 0 ≤ s → HasDerivAt g (-(Real.exp (P.μ * s) *
      (P.δ * (x s (.inl 1) + x s (.inr 2)) + P.δ₁ * x s (.inl 3)))) s := by
    intro s hs
    have h1 := ((hN s hs).sub_const (P.Λ / P.μ)).mul
      ((hasDerivAt_id s).const_mul P.μ).exp
    convert h1 using 1
    · funext r
      simp [hg]
    · rw [sum_field]
      simp only [id]
      field_simp
      ring
  have hanti : AntitoneOn g (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact fun s hs => (hgd s hs).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      exact (hgd s (le_of_lt hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      rw [(hgd s (le_of_lt hs)).deriv]
      obtain ⟨h1, h3, h2⟩ := hnn s (le_of_lt hs)
      have : 0 ≤ P.δ * (x s (.inl 1) + x s (.inr 2)) + P.δ₁ * x s (.inl 3) := by
        have := hP.δ_nonneg; have := hP.δ₁_nonneg; positivity
      have := Real.exp_pos (P.μ * s)
      nlinarith
  have hle : g t ≤ g 0 := hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
  simp only [hg, mul_zero, Real.exp_zero, mul_one] at hle
  have he : Real.exp (P.μ * t) * Real.exp (-(P.μ * t)) = 1 := by
    rw [← Real.exp_add]; simp
  have hpos := Real.exp_pos (-(P.μ * t))
  have h2 := mul_le_mul_of_nonneg_right hle hpos.le
  rw [mul_assoc, he, mul_one] at h2
  linarith

/-! ### The next-generation matrix -/

/-- **New-infection shares at the disease-free state.** `S⁰/N⁰ = μ/(σ + μ)` split by `η`, and
`(1 - ρ) V⁰/N⁰ = (1 - ρ) σ/(σ + μ)` split by `ϕ`, for the classes `A, I, A₁, I₁`.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Section 3, the constants `B₁, …, B₄` after
Eq. (16), divided by `β`. -/
noncomputable def newInfectionShares (P : Params) : Fin 4 → ℝ :=
  ![P.η * P.μ / (P.σ + P.μ), (1 - P.η) * P.μ / (P.σ + P.μ),
    P.ϕ * (1 - P.ρ) * P.σ / (P.σ + P.μ), (1 - P.ϕ) * (1 - P.ρ) * P.σ / (P.σ + P.μ)]

/-- **Relative infectiousness.** `(ν, 1, ν₁, κ)` for the classes `A, I, A₁, I₁`.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Section 2, Eq. (2). -/
def infectivity (P : Params) : Fin 4 → ℝ := ![P.ν, 1, P.ν₁, P.κ]

/-- **The new-infection matrix `F`.** `F i j = β u i w j` with `u = newInfectionShares P` and
`w = infectivity P`, on the transmitting classes `A, I, A₁, I₁`.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Appendix B, matrix `J_F` of Eq. (B.2) (its
first four rows and columns). -/
noncomputable def newInfections (P : Params) : Matrix (Fin 4) (Fin 4) ℝ :=
  P.β • vecMulVec (newInfectionShares P) (infectivity P)

/-- **The transition matrix `V`.** `diag(k₁, k₂, k₃, k₄)` on the classes `A, I, A₁, I₁`.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Appendix B, matrix `J_U` of Eq. (B.2) (its
first four rows and columns). -/
def transitions (P : Params) : Matrix (Fin 4) (Fin 4) ℝ :=
  diagonal ![P.k₁, P.k₂, P.k₃, P.k₄]

/-- **Coupling block of the Jacobian.** Rows `S, V, Q, R`, columns `A, I, A₁, I₁`.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Appendix C, the Jacobian `J(E₀)` of Eq. (C.4).
-/
noncomputable def couplingBlock (P : Params) : Matrix (Fin 4) (Fin 4) ℝ :=
  of ![fun j => -(P.β * P.μ / (P.σ + P.μ) * infectivity P j),
    fun j => -((1 - P.ρ) * P.β * P.σ / (P.σ + P.μ) * infectivity P j),
    ![P.θ, P.ε, P.θ₁, P.ε₁], ![P.γ₁, P.γ₂, P.γ₄, P.γ₅]]

/-- **Uninfected block of the Jacobian.** Rows and columns `S, V, Q, R`.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Appendix C, the Jacobian `J(E₀)` of Eq. (C.4).
-/
def uninfectedBlock (P : Params) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-(P.σ + P.μ), 0, 0, P.φ; P.σ, -P.μ, 0, P.ω - P.φ; 0, 0, -P.k₅, 0;
    0, 0, P.γ₃, -(P.ω + P.μ)]

/-- **The Jacobian at the disease-free state.** `[[F - V, 0], [C, D]]` in the block order
`(A, I, A₁, I₁ | S, V, Q, R)`.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Appendix C, the Jacobian `J(E₀)` of Eq. (C.4)
(rows and columns reordered). -/
noncomputable def dfeJacobian (P : Params) : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℝ :=
  fromBlocks (newInfections P - transitions P) 0 (couplingBlock P) (uninfectedBlock P)

private theorem mem_spectrum_vecMulVec (a b : Fin 4 → ℂ) {z : ℂ} (hz : z ≠ 0) :
    z ∈ spectrum ℂ (vecMulVec a b) ↔ z = b ⬝ᵥ a := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_vecMulVec, Polynomial.IsRoot.def]
  simp only [Polynomial.eval_sub, Polynomial.eval_smul, Polynomial.eval_pow, Polynomial.eval_X,
    smul_eq_mul, Fintype.card_fin, dotProduct_comm a b]
  constructor
  · intro h
    have : z ^ 3 * (z - b ⬝ᵥ a) = 0 := by linear_combination h
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (pow_ne_zero 3 hz))
  · intro h
    rw [h]
    ring

private theorem spectralRadius_vecMulVec (a b : Fin 4 → ℂ) :
    spectralRadius ℂ (vecMulVec a b) = (‖b ⬝ᵥ a‖₊ : ℝ≥0∞) := by
  rw [spectralRadius_eq_of_unital]
  simp only [eNorm_eq_nnNorm]
  apply le_antisymm
  · refine iSup₂_le fun z hz => ?_
    by_cases h0 : z = 0
    · simp [h0]
    · rw [(mem_spectrum_vecMulVec a b h0).1 hz]
  · by_cases h0 : b ⬝ᵥ a = 0
    · simp [h0]
    · exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ (vecMulVec a b)) => (‖k‖₊ : ℝ≥0∞))
        (b ⬝ᵥ a) ((mem_spectrum_vecMulVec a b h0).2 rfl)

/-- **The reproduction number is nonnegative.** For admissible parameters, `0 ≤ R₀`.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Section 3, Eq. (16). -/
private theorem reproductionNumber_nonneg (hP : P.Valid) : 0 ≤ reproductionNumber P := by
  obtain ⟨h1, h2, h3, h4, -⟩ := k_pos hP
  have hσμ : 0 < P.σ + P.μ := add_pos_of_nonneg_of_pos hP.σ_nonneg hP.μ_pos
  have e1 : 0 ≤ 1 - P.η := sub_nonneg.2 hP.η_le_one
  have e2 : 0 ≤ 1 - P.ϕ := sub_nonneg.2 hP.ϕ_le_one
  have e3 : 0 ≤ 1 - P.ρ := sub_nonneg.2 hP.ρ_le_one
  have := hP.ν_nonneg; have := hP.η_nonneg; have := hP.β_nonneg; have := hP.μ_pos.le
  have := hP.ν₁_nonneg; have := hP.ϕ_nonneg; have := hP.σ_nonneg; have := hP.κ_nonneg
  unfold reproductionNumber
  positivity

/-- **`F` is nonnegative.** For admissible parameters every entry of `newInfections P` is
nonnegative.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Appendix B, Eq. (B.2). -/
private theorem newInfections_nonneg (hP : P.Valid) (i j : Fin 4) : 0 ≤ newInfections P i j := by
  have hσμ : 0 < P.σ + P.μ := add_pos_of_nonneg_of_pos hP.σ_nonneg hP.μ_pos
  have e1 : 0 ≤ 1 - P.η := sub_nonneg.2 hP.η_le_one
  have e2 : 0 ≤ 1 - P.ϕ := sub_nonneg.2 hP.ϕ_le_one
  have e3 : 0 ≤ 1 - P.ρ := sub_nonneg.2 hP.ρ_le_one
  have := hP.ν_nonneg; have := hP.η_nonneg; have := hP.β_nonneg; have := hP.μ_pos.le
  have := hP.ν₁_nonneg; have := hP.ϕ_nonneg; have := hP.σ_nonneg; have := hP.κ_nonneg
  simp only [newInfections]
  refine mul_nonneg hP.β_nonneg (mul_nonneg ?_ ?_)
  · fin_cases i <;> simp only [newInfectionShares, Fin.zero_eta, Fin.isValue, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val] <;> positivity
  · fin_cases j <;> simp only [infectivity, Fin.zero_eta, Fin.isValue, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val] <;> positivity

/-- **`V` is a nonsingular M-matrix.** For admissible parameters, `transitions P` is a
nonsingular M-matrix.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Appendix B, Eq. (B.2). -/
private theorem transitions_isNonsingularMMatrix (hP : P.Valid) :
    (transitions P).IsNonsingularMMatrix := by
  obtain ⟨h1, h2, h3, h4, -⟩ := k_pos hP
  exact isNonsingularMMatrix_diagonal fun i => by fin_cases i <;> simpa

/-- **The uninfected block is Hurwitz.** For admissible parameters every eigenvalue of
`uninfectedBlock P` has negative real part.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Appendix C, Eq. (C.4). -/
private theorem isHurwitz_uninfectedBlock (hP : P.Valid) : (uninfectedBlock P).IsHurwitz := by
  have h5 := (k_pos hP).2.2.2.2
  have := hP.μ_pos; have := hP.σ_nonneg; have := hP.φ_nonneg; have := hP.φ_le_ω
  have := hP.γ₃_nonneg; have := hP.δ_nonneg
  apply isHurwitz_of_sum_col_neg
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [uninfectedBlock] at hij ⊢ <;> linarith
  · intro j
    fin_cases j <;> simp [uninfectedBlock, Fin.sum_univ_four, Params.k₅] <;> linarith

/-- **`R₀` is the spectral radius of `F V⁻¹`.** For admissible parameters,
`reproductionNumber P = R0 (newInfections P) (transitions P)`, the spectral radius of `F V⁻¹`
for `F = newInfections P` and `V = transitions P`.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Appendix B, Eqs. (B.1), (B.4) and (B.5). -/
theorem reproductionNumber_eq_R0 (hP : P.Valid) :
    reproductionNumber P = R0 (newInfections P) (transitions P) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := k_pos hP
  have hσμ : P.σ + P.μ ≠ 0 := (add_pos_of_nonneg_of_pos hP.σ_nonneg hP.μ_pos).ne'
  have hinv : (transitions P)⁻¹ = diagonal ![P.k₁⁻¹, P.k₂⁻¹, P.k₃⁻¹, P.k₄⁻¹] := by
    apply Matrix.inv_eq_right_inv
    rw [transitions, diagonal_mul_diagonal]
    convert (diagonal_one : diagonal (fun _ : Fin 4 => (1 : ℝ)) = 1) using 2
    funext i
    fin_cases i <;> simp [h1.ne', h2.ne', h3.ne', h4.ne']
  have hmap : (newInfections P * (transitions P)⁻¹).map (algebraMap ℝ ℂ) =
      vecMulVec (fun i => ((P.β * newInfectionShares P i : ℝ) : ℂ))
        (fun j => ((infectivity P j * ![P.k₁⁻¹, P.k₂⁻¹, P.k₃⁻¹, P.k₄⁻¹] j : ℝ) : ℂ)) := by
    rw [hinv, newInfections]
    ext i j
    simp [vecMulVec_apply, mul_diagonal]
    ring
  rw [R0, hmap, spectralRadius_vecMulVec, ENNReal.coe_toReal, coe_nnNorm]
  have hdot : (fun j => ((infectivity P j * ![P.k₁⁻¹, P.k₂⁻¹, P.k₃⁻¹, P.k₄⁻¹] j : ℝ) : ℂ)) ⬝ᵥ
      (fun i => ((P.β * newInfectionShares P i : ℝ) : ℂ)) = ((reproductionNumber P : ℝ) : ℂ) := by
    simp only [dotProduct, Fin.sum_univ_four]
    push_cast
    simp [infectivity, newInfectionShares, reproductionNumber]
    field_simp
  rw [hdot, Complex.norm_real, Real.norm_of_nonneg (reproductionNumber_nonneg hP)]


/-- **Derivative of the field at the disease-free state.** For admissible parameters, the field
has derivative `dfeJacobian P` at `dfe P`.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Appendix C, Eq. (C.4) (rows and columns
reordered). -/
theorem hasFDerivAt_field_dfe (hP : P.Valid) :
    HasFDerivAt (field P) (LinearMap.toContinuousLinearMap (Matrix.toLin' (dfeJacobian P)))
      (dfe P) := by
  have hμ := hP.μ_pos.ne'
  have hσμ : P.σ + P.μ ≠ 0 := (add_pos_of_nonneg_of_pos hP.σ_nonneg hP.μ_pos).ne'
  have hΛ := hP.Λ_pos.ne'
  have hp : ∀ k : Fin 4 ⊕ Fin 4, HasFDerivAt (fun z : Fin 4 ⊕ Fin 4 → ℝ => z k)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ⊕ Fin 4 => ℝ) k) (dfe P) :=
    fun k => hasFDerivAt_apply k (dfe P)
  have hN : HasFDerivAt totalPopulation
      (∑ k, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ⊕ Fin 4 => ℝ) k) (dfe P) := by
    unfold totalPopulation
    exact HasFDerivAt.fun_sum fun k _ => hp k
  have hNd : totalPopulation (dfe P) = P.Λ / P.μ := totalPopulation_dfe hP
  have hN0 : totalPopulation (dfe P) ≠ 0 := by rw [hNd]; exact div_ne_zero hΛ hμ
  have hinv := (hasFDerivAt_inv hN0).comp (dfe P) hN
  have hL := (((hp (.inl 1)).add ((hp (.inl 0)).const_mul P.ν)).add
    ((hp (.inl 2)).const_mul P.ν₁)).add ((hp (.inl 3)).const_mul P.κ)
  have hload : infectiousLoad P (dfe P) = 0 := by simp [infectiousLoad, dfe]
  have hgS := (hL.const_mul P.β).mul ((hp (.inr 0)).mul hinv)
  have hgV := (hL.const_mul P.β).mul ((hp (.inr 1)).mul hinv)
  have hd0 : dfe P (.inl 0) = 0 := rfl
  have hd1 : dfe P (.inl 1) = 0 := rfl
  have hd2 : dfe P (.inl 2) = 0 := rfl
  have hd3 : dfe P (.inl 3) = 0 := rfl
  have hdS : dfe P (.inr 0) = P.Λ / (P.σ + P.μ) := rfl
  have hdV : dfe P (.inr 1) = P.σ * P.Λ / (P.μ * (P.σ + P.μ)) := rfl
  rw [hasFDerivAt_pi']
  rintro (i | j)
  · fin_cases i
    · have h := (hgS.const_mul P.η).sub ((hp (.inl 0)).const_mul P.k₁)
      refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
      · ext v
        simp [dfeJacobian, newInfections, transitions, newInfectionShares, infectivity,
          Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          Fin.sum_univ_four, hd0, hd1, hd2, hd3, hdS, hNd]
        field_simp
        ring
      · simp [field, forceOfInfection, infectiousLoad]
        ring
    · have h := (hgS.const_mul (1 - P.η)).sub ((hp (.inl 1)).const_mul P.k₂)
      refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
      · ext v
        simp [dfeJacobian, newInfections, transitions, newInfectionShares, infectivity,
          Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          Fin.sum_univ_four, hd0, hd1, hd2, hd3, hdS, hNd]
        field_simp
        ring
      · simp [field, forceOfInfection, infectiousLoad]
        ring
    · have h := (hgV.const_mul (P.ϕ * (1 - P.ρ))).sub ((hp (.inl 2)).const_mul P.k₃)
      refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
      · ext v
        simp [dfeJacobian, newInfections, transitions, newInfectionShares, infectivity,
          Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          Fin.sum_univ_four, hd0, hd1, hd2, hd3, hdV, hNd]
        field_simp
        ring
      · simp [field, forceOfInfection, infectiousLoad]
        ring
    · have h := (hgV.const_mul ((1 - P.ϕ) * (1 - P.ρ))).sub ((hp (.inl 3)).const_mul P.k₄)
      refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
      · ext v
        simp [dfeJacobian, newInfections, transitions, newInfectionShares, infectivity,
          Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          Fin.sum_univ_four, hd0, hd1, hd2, hd3, hdV, hNd]
        field_simp
        ring
      · simp [field, forceOfInfection, infectiousLoad]
        ring
  · fin_cases j
    · have h := (((hasFDerivAt_const P.Λ (dfe P)).sub hgS).sub
        ((hp (.inr 0)).const_mul (P.σ + P.μ))).add ((hp (.inr 3)).const_mul P.φ)
      refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
      · ext v
        simp [dfeJacobian, couplingBlock, uninfectedBlock, infectivity,
          Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          Fin.sum_univ_four, hd0, hd1, hd2, hd3, hdS, hNd]
        field_simp
        ring
      · simp [field, forceOfInfection, infectiousLoad]
        ring
    · have h := ((((hp (.inr 0)).const_mul P.σ).sub (hgV.const_mul (1 - P.ρ))).sub
        ((hp (.inr 1)).const_mul P.μ)).add ((hp (.inr 3)).const_mul (P.ω - P.φ))
      refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
      · ext v
        simp [dfeJacobian, couplingBlock, uninfectedBlock, infectivity,
          Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          Fin.sum_univ_four, hd0, hd1, hd2, hd3, hdV, hNd]
        field_simp
        ring
      · simp [field, forceOfInfection, infectiousLoad]
        ring
    · have h := (((((hp (.inl 0)).const_mul P.θ).add ((hp (.inl 2)).const_mul P.θ₁)).add
        ((hp (.inl 1)).const_mul P.ε)).add ((hp (.inl 3)).const_mul P.ε₁)).sub
        ((hp (.inr 2)).const_mul P.k₅)
      refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
      · ext v
        simp [dfeJacobian, couplingBlock, uninfectedBlock, Matrix.toLin'_apply, Matrix.mulVec,
          dotProduct, Fintype.sum_sum_type, Fin.sum_univ_four]
        ring
      · simp [field]
    · have h := (((((hp (.inl 0)).const_mul P.γ₁).add ((hp (.inl 1)).const_mul P.γ₂)).add
        ((hp (.inr 2)).const_mul P.γ₃)).add ((hp (.inl 2)).const_mul P.γ₄)).add
        ((hp (.inl 3)).const_mul P.γ₅) |>.sub ((hp (.inr 3)).const_mul (P.ω + P.μ))
      refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
      · ext v
        simp [dfeJacobian, couplingBlock, uninfectedBlock, Matrix.toLin'_apply, Matrix.mulVec,
          dotProduct, Fintype.sum_sum_type, Fin.sum_univ_four]
        ring
      · simp [field]

/-- **Linear threshold.** For admissible parameters, every eigenvalue of the Jacobian at
the disease-free state has negative real part iff `R₀ < 1`.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Section 3, Theorem 3.4. -/
theorem isHurwitz_dfeJacobian_iff (hP : P.Valid) :
    (dfeJacobian P).IsHurwitz ↔ reproductionNumber P < 1 := by
  rw [dfeJacobian, isHurwitz_fromBlocks_zero₁₂_iff,
    isHurwitz_sub_iff_R0_lt_one (newInfections_nonneg hP) (transitions_isNonsingularMMatrix hP),
    ← reproductionNumber_eq_R0 hP]
  exact and_iff_left (isHurwitz_uninfectedBlock hP)

/-- **Local exponential decay below the threshold.** For admissible parameters with
`R₀ < 1` there are `r, K, α > 0` such that every solution defined on `[0, ∞)` with
`‖x(0) - E₀‖ < r` satisfies `‖x(t) - E₀‖ ≤ K e^{-α t} ‖x(0) - E₀‖` for `t ≥ 0`.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Section 3, Theorem 3.4. -/
theorem globalSolution_decay_of_reproductionNumber_lt_one (hP : P.Valid)
    (h : reproductionNumber P < 1) :
    ∃ r K α : ℝ, 0 < r ∧ 0 < K ∧ 0 < α ∧ ∀ x : ℝ → Fin 4 ⊕ Fin 4 → ℝ,
      (∀ t, 0 ≤ t → HasDerivAt x (field P (x t)) t) → ‖x 0 - dfe P‖ < r →
        ∀ t, 0 ≤ t → ‖x t - dfe P‖ ≤ K * Real.exp (-(α * t)) * ‖x 0 - dfe P‖ :=
  globalSolution_decay_of_R0_lt_one (field_dfe hP) (hasFDerivAt_field_dfe hP)
    (newInfections_nonneg hP) (transitions_isNonsingularMMatrix hP) (isHurwitz_uninfectedBlock hP)
    (by rwa [← reproductionNumber_eq_R0 hP])

/-- **Linear instability above the threshold.** For admissible parameters with `R₀ > 1`, the
Jacobian at the disease-free state has an eigenvalue with positive real part.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Section 3, Theorem 3.4. -/
theorem exists_re_pos_of_one_lt_reproductionNumber (hP : P.Valid)
    (h : 1 < reproductionNumber P) :
    ∃ z ∈ spectrum ℂ ((dfeJacobian P).map (algebraMap ℝ ℂ)), 0 < z.re :=
  exists_re_pos_jacobian_of_one_lt_R0 _ _ (newInfections_nonneg hP)
    (transitions_isNonsingularMMatrix hP) (by rwa [← reproductionNumber_eq_R0 hP])


/-! ### A perfect vaccine -/

/-- **Infectiousness of the unvaccinated classes.** `c_S = ν η / k₁ + (1 - η) / k₂`.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Section 3, the constant `D₃ = 1 - β c_S` after
Eq. (24). -/
noncomputable def unvaccinatedInfectiousness (P : Params) : ℝ :=
  P.ν * P.η / P.k₁ + (1 - P.η) / P.k₂

/-- **The reproduction number of a perfect vaccine.** If `ρ = 1`, then
`R₀ = β μ c_S / (σ + μ)`.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Section 3, Eq. (17). -/
theorem reproductionNumber_of_perfect (hρ : P.ρ = 1) :
    reproductionNumber P = P.β * P.μ * unvaccinatedInfectiousness P / (P.σ + P.μ) := by
  simp only [reproductionNumber, unvaccinatedInfectiousness, hρ, sub_self, mul_zero, zero_mul,
    add_zero, div_eq_mul_inv, mul_inv]
  ring

private theorem endemic_relations (hP : P.Valid) (hρ : P.ρ = 1) {x : Fin 4 ⊕ Fin 4 → ℝ}
    (hx0 : ∀ i, 0 ≤ x i) (hx : field P x = 0) (hload : 0 < infectiousLoad P x) :
    x (.inl 2) = 0 ∧ x (.inl 3) = 0 ∧
      x (.inl 0) = P.η * forceOfInfection P x * x (.inr 0) / P.k₁ ∧
      x (.inl 1) = (1 - P.η) * forceOfInfection P x * x (.inr 0) / P.k₂ ∧
      totalPopulation x = P.β * x (.inr 0) * unvaccinatedInfectiousness P ∧
      0 < x (.inr 0) ∧ 0 < forceOfInfection P x ∧
      P.μ * x (.inr 1) = P.σ * x (.inr 0) + (P.ω - P.φ) * x (.inr 3) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := k_pos hP
  have eA := congrFun hx (.inl 0)
  have eI := congrFun hx (.inl 1)
  have eA₁ := congrFun hx (.inl 2)
  have eI₁ := congrFun hx (.inl 3)
  have eV := congrFun hx (.inr 1)
  simp only [field, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Matrix.cons_val] at eA eI eA₁ eI₁ eV
  rw [hρ, sub_self] at eA₁ eI₁ eV
  have hA₁ : x (.inl 2) = 0 := by
    have : P.k₃ * x (.inl 2) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left h3.ne'
  have hI₁ : x (.inl 3) = 0 := by
    have : P.k₄ * x (.inl 3) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left h4.ne'
  have hA : x (.inl 0) = P.η * forceOfInfection P x * x (.inr 0) / P.k₁ := by
    rw [eq_div_iff h1.ne']
    linarith
  have hI : x (.inl 1) = (1 - P.η) * forceOfInfection P x * x (.inr 0) / P.k₂ := by
    rw [eq_div_iff h2.ne']
    linarith
  have hL : infectiousLoad P x =
      forceOfInfection P x * x (.inr 0) * unvaccinatedInfectiousness P := by
    rw [infectiousLoad, hA₁, hI₁, hA, hI, unvaccinatedInfectiousness]
    ring
  have hN0 : totalPopulation x ≠ 0 := by
    intro h0
    have : forceOfInfection P x = 0 := by rw [forceOfInfection, h0, div_zero]
    rw [hL, this, zero_mul, zero_mul] at hload
    exact lt_irrefl 0 hload
  have hfN : forceOfInfection P x * totalPopulation x = P.β * infectiousLoad P x := by
    rw [forceOfInfection, div_mul_cancel₀ _ hN0]
  have hf0 : forceOfInfection P x ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hfN
    have := hP.β_nonneg
    rcases (mul_eq_zero.1 hfN.symm) with hb | hb
    · rw [hL, h0, zero_mul, zero_mul] at hload
      exact lt_irrefl 0 hload
    · rw [hb] at hload
      exact lt_irrefl 0 hload
  have hN : totalPopulation x = P.β * x (.inr 0) * unvaccinatedInfectiousness P := by
    apply mul_left_cancel₀ hf0
    rw [hfN, hL]
    ring
  have hS0 : x (.inr 0) ≠ 0 := by
    intro h0
    rw [hL, h0, mul_zero, zero_mul] at hload
    exact lt_irrefl 0 hload
  have hS : 0 < x (.inr 0) := lt_of_le_of_ne (hx0 _) (Ne.symm hS0)
  have hfpos : 0 < forceOfInfection P x := by
    rw [hL] at hload
    have hc : 0 ≤ unvaccinatedInfectiousness P := by
      have := hP.ν_nonneg; have := hP.η_nonneg; have e1 : 0 ≤ 1 - P.η := sub_nonneg.2 hP.η_le_one
      unfold unvaccinatedInfectiousness
      positivity
    by_contra hneg
    replace hneg := not_lt.1 hneg
    have : forceOfInfection P x * x (.inr 0) * unvaccinatedInfectiousness P ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hneg hS.le) hc
    linarith
  refine ⟨hA₁, hI₁, hA, hI, hN, hS, hfpos, ?_⟩
  linarith

/-- **No endemic equilibrium at or below the threshold for a perfect vaccine.** For admissible
parameters with `ρ = 1`, every nonnegative equilibrium with positive infectious load has
`R₀ > 1`.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Section 3, Eq. (18) and the discussion after
Theorem 3.7 (no backward bifurcation for `ρ = 1`, `ω = 0`). -/
theorem one_lt_reproductionNumber_of_perfect (hP : P.Valid) (hρ : P.ρ = 1)
    {x : Fin 4 ⊕ Fin 4 → ℝ} (hx0 : ∀ i, 0 ≤ x i) (hx : field P x = 0)
    (hload : 0 < infectiousLoad P x) : 1 < reproductionNumber P := by
  obtain ⟨hA₁, hI₁, -, -, hN, hS, -, hV⟩ := endemic_relations hP hρ hx0 hx hload
  have hσμ : 0 < P.σ + P.μ := add_pos_of_nonneg_of_pos hP.σ_nonneg hP.μ_pos
  have hAI : 0 < x (.inl 0) + x (.inl 1) := by
    by_contra hc
    replace hc := not_lt.1 hc
    have h0 : x (.inl 0) = 0 := by linarith [hx0 (.inl 0), hx0 (.inl 1)]
    have h1 : x (.inl 1) = 0 := by linarith [hx0 (.inl 0), hx0 (.inl 1)]
    rw [infectiousLoad, h0, h1, hA₁, hI₁] at hload
    simp at hload
  have hNexp : totalPopulation x = x (.inl 0) + x (.inl 1) + x (.inl 2) + x (.inl 3) +
      x (.inr 0) + x (.inr 1) + x (.inr 2) + x (.inr 3) := by
    simp only [totalPopulation, Fintype.sum_sum_type, Fin.sum_univ_four]
    ring
  have key : P.β * P.μ * unvaccinatedInfectiousness P * x (.inr 0) - (P.σ + P.μ) * x (.inr 0) =
      (P.ω - P.φ) * x (.inr 3) + P.μ * (x (.inl 0) + x (.inl 1)) + P.μ * x (.inr 2) +
        P.μ * x (.inr 3) := by
    linear_combination (-P.μ) * hN + P.μ * hNexp + hV + P.μ * hA₁ + P.μ * hI₁
  have hpos : 0 < (P.ω - P.φ) * x (.inr 3) + P.μ * (x (.inl 0) + x (.inl 1)) +
      P.μ * x (.inr 2) + P.μ * x (.inr 3) := by
    have := mul_nonneg (sub_nonneg.2 hP.φ_le_ω) (hx0 (.inr 3))
    have := mul_pos hP.μ_pos hAI
    have := mul_nonneg hP.μ_pos.le (hx0 (.inr 2))
    have := mul_nonneg hP.μ_pos.le (hx0 (.inr 3))
    linarith
  rw [reproductionNumber_of_perfect hρ, lt_div_iff₀ hσμ, one_mul]
  have : (P.σ + P.μ) * x (.inr 0) < P.β * P.μ * unvaccinatedInfectiousness P * x (.inr 0) := by
    linarith
  exact lt_of_mul_lt_mul_right this hS.le


/-! ### A perfect and durable vaccine: the endemic equilibrium -/

/-- **Isolation share.** `t₁ = θ η / k₁ + ε (1 - η) / k₂`.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Section 3, the constant `t₁` after Eq. (21).
-/
noncomputable def isolationShare (P : Params) : ℝ :=
  P.θ * P.η / P.k₁ + P.ε * (1 - P.η) / P.k₂

/-- **Recovery share.** `t₃ = γ₁ η / k₁ + γ₂ (1 - η) / k₂ + γ₃ t₁ / k₅`.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Section 3, Eq. (18) (the `Q` and `R` equations
at an equilibrium with `ω = 0`). -/
noncomputable def recoveryShare (P : Params) : ℝ :=
  P.γ₁ * P.η / P.k₁ + P.γ₂ * (1 - P.η) / P.k₂ + P.γ₃ * isolationShare P / P.k₅

/-- **Residence time after infection.** `D = η / k₁ + (1 - η) / k₂ + t₁ / k₅ + t₃ / μ`.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Section 3, Eqs. (18) and (20) (the total `N*`
of an equilibrium with `ω = 0`). -/
noncomputable def infectedResidence (P : Params) : ℝ :=
  P.η / P.k₁ + (1 - P.η) / P.k₂ + isolationShare P / P.k₅ + recoveryShare P / P.μ

/-- **Endemic force of infection.** `λ* = (σ + μ) (R₀ - 1) / (μ D)`.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Section 3, Eqs. (18)–(20) solved for `λ*` when
`ρ = 1` and `ω = 0` (the endemic equilibrium (25)). -/
noncomputable def endemicForce (P : Params) : ℝ :=
  (P.σ + P.μ) * (reproductionNumber P - 1) / (P.μ * infectedResidence P)

/-- **Endemic susceptibles.** `S* = Λ / (λ* + σ + μ)`.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Section 3, Eq. (18) (the `S` equation with
`φ = 0`). -/
noncomputable def endemicSusceptible (P : Params) : ℝ :=
  P.Λ / (endemicForce P + P.σ + P.μ)

/-- **The endemic state.** `A* = η λ* S* / k₁`, `I* = (1 - η) λ* S* / k₂`, `A₁* = I₁* = 0`,
`S*`, `V* = σ S* / μ`, `Q* = t₁ λ* S* / k₅` and `R* = t₃ λ* S* / μ`.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Section 3, Eq. (25), with the entries given by
Eq. (18). -/
noncomputable def endemicState (P : Params) : Fin 4 ⊕ Fin 4 → ℝ :=
  Sum.elim ![P.η * endemicForce P * endemicSusceptible P / P.k₁,
      (1 - P.η) * endemicForce P * endemicSusceptible P / P.k₂, 0, 0]
    ![endemicSusceptible P, P.σ * endemicSusceptible P / P.μ,
      isolationShare P * endemicForce P * endemicSusceptible P / P.k₅,
      recoveryShare P * endemicForce P * endemicSusceptible P / P.μ]

private theorem durable_facts (hP : P.Valid) :
    0 < infectedResidence P ∧ 0 ≤ isolationShare P ∧ 0 ≤ recoveryShare P ∧
      0 ≤ unvaccinatedInfectiousness P := by
  obtain ⟨h1, h2, -, -, h5⟩ := k_pos hP
  have e1 : 0 ≤ 1 - P.η := sub_nonneg.2 hP.η_le_one
  have := hP.η_nonneg; have := hP.θ_nonneg; have := hP.ε_nonneg; have := hP.γ₁_nonneg
  have := hP.γ₂_nonneg; have := hP.γ₃_nonneg; have := hP.ν_nonneg; have hμ := hP.μ_pos
  have ht1 : 0 ≤ isolationShare P := by unfold isolationShare; positivity
  have ht3 : 0 ≤ recoveryShare P := by unfold recoveryShare; positivity
  have hfirst : 0 < P.η / P.k₁ + (1 - P.η) / P.k₂ := by
    rcases lt_or_eq_of_le e1 with he | he
    · have : 0 < (1 - P.η) / P.k₂ := div_pos he h2
      have : 0 ≤ P.η / P.k₁ := by positivity
      linarith
    · have : P.η = 1 := by linarith
      rw [this, sub_self, zero_div, add_zero]
      exact div_pos one_pos h1
  refine ⟨?_, ht1, ht3, by unfold unvaccinatedInfectiousness; positivity⟩
  unfold infectedResidence
  have : 0 ≤ isolationShare P / P.k₅ := by positivity
  have : 0 ≤ recoveryShare P / P.μ := by positivity
  linarith

private theorem endemicForce_mul_infectedResidence (hP : P.Valid) (hρ : P.ρ = 1) :
    endemicForce P * infectedResidence P =
      P.β * unvaccinatedInfectiousness P - 1 - P.σ / P.μ := by
  have hD := (durable_facts hP).1
  have hμ := hP.μ_pos.ne'
  have hσμ : P.σ + P.μ ≠ 0 := (add_pos_of_nonneg_of_pos hP.σ_nonneg hP.μ_pos).ne'
  rw [endemicForce, reproductionNumber_of_perfect hρ]
  field_simp
  ring

/-- **The endemic state is an equilibrium.** For admissible parameters with `ρ = 1`, `ω = 0`
and `R₀ > 1`, `field P (endemicState P) = 0`.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Section 3, Eq. (25). -/
theorem field_endemicState (hP : P.Valid) (hρ : P.ρ = 1) (hω : P.ω = 0)
    (h : 1 < reproductionNumber P) : field P (endemicState P) = 0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := k_pos hP
  obtain ⟨hD, ht1, ht3, hc⟩ := durable_facts hP
  have hμ := hP.μ_pos
  have hσμ : 0 < P.σ + P.μ := add_pos_of_nonneg_of_pos hP.σ_nonneg hP.μ_pos
  have hφ : P.φ = 0 := le_antisymm (hω ▸ hP.φ_le_ω) hP.φ_nonneg
  have hL : 0 < endemicForce P := by
    unfold endemicForce
    have : 0 < reproductionNumber P - 1 := by linarith
    exact div_pos (mul_pos hσμ this) (mul_pos hμ hD)
  have hS : 0 < endemicSusceptible P := by
    unfold endemicSusceptible
    exact div_pos hP.Λ_pos (by linarith [hP.σ_nonneg])
  have hβc : 0 < P.β * unvaccinatedInfectiousness P := by
    rw [reproductionNumber_of_perfect hρ] at h
    have h' := (lt_div_iff₀ hσμ).1 h
    nlinarith
  have hLD := endemicForce_mul_infectedResidence hP hρ
  have hload : infectiousLoad P (endemicState P) =
      endemicForce P * endemicSusceptible P * unvaccinatedInfectiousness P := by
    simp only [infectiousLoad, endemicState, unvaccinatedInfectiousness, Sum.elim_inl,
      Matrix.cons_val]
    ring
  have hN : totalPopulation (endemicState P) =
      endemicSusceptible P * (P.β * unvaccinatedInfectiousness P) := by
    have e : totalPopulation (endemicState P) = endemicSusceptible P *
        (1 + P.σ / P.μ + endemicForce P * infectedResidence P) := by
      simp only [totalPopulation, Fintype.sum_sum_type, Fin.sum_univ_four, endemicState,
        Sum.elim_inl, Sum.elim_inr, Matrix.cons_val, infectedResidence]
      ring
    rw [e, hLD]
    ring
  have hforce : forceOfInfection P (endemicState P) = endemicForce P := by
    rw [forceOfInfection, hload, hN, div_eq_iff (mul_ne_zero hS.ne' hβc.ne')]
    ring
  have hLσμ : endemicForce P + P.σ + P.μ ≠ 0 := by linarith
  funext i
  rcases i with i | i <;> fin_cases i <;> simp only [field, hforce] <;>
    simp [endemicState, hρ, hω, hφ, isolationShare, recoveryShare, endemicSusceptible] <;>
    field_simp <;> ring

/-- **Uniqueness of the endemic equilibrium.** For admissible parameters with `ρ = 1` and
`ω = 0`, every nonnegative equilibrium with positive infectious load is `endemicState P`.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Section 3, Eq. (25). -/
theorem eq_endemicState (hP : P.Valid) (hρ : P.ρ = 1) (hω : P.ω = 0)
    {x : Fin 4 ⊕ Fin 4 → ℝ} (hx0 : ∀ i, 0 ≤ x i) (hx : field P x = 0)
    (hload : 0 < infectiousLoad P x) : x = endemicState P := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := k_pos hP
  obtain ⟨hD, ht1, ht3, hc⟩ := durable_facts hP
  have hμ := hP.μ_pos
  have hφ : P.φ = 0 := le_antisymm (hω ▸ hP.φ_le_ω) hP.φ_nonneg
  obtain ⟨hA₁, hI₁, hA, hI, hN, hS, hf, hV⟩ := endemic_relations hP hρ hx0 hx hload
  rw [hω, hφ, sub_zero, zero_mul, add_zero] at hV
  have eS := congrFun hx (.inr 0)
  have eQ := congrFun hx (.inr 2)
  have eR := congrFun hx (.inr 3)
  simp only [field, Sum.elim_inr, Pi.zero_apply, Matrix.cons_val] at eS eQ eR
  rw [hφ, zero_mul, add_zero] at eS
  rw [hω, zero_add] at eR
  set f := forceOfInfection P x with hfdef
  have hVx : x (.inr 1) = P.σ * x (.inr 0) / P.μ := by
    rw [eq_div_iff hμ.ne']
    linarith
  have hQx : x (.inr 2) = isolationShare P * f * x (.inr 0) / P.k₅ := by
    rw [eq_div_iff h5.ne']
    have : P.k₅ * x (.inr 2) = P.θ * x (.inl 0) + P.ε * x (.inl 1) := by
      rw [hA₁, hI₁] at eQ
      linarith
    rw [mul_comm] at this
    rw [this, hA, hI, isolationShare]
    ring
  have hRx : x (.inr 3) = recoveryShare P * f * x (.inr 0) / P.μ := by
    rw [eq_div_iff hμ.ne']
    have : P.μ * x (.inr 3) = P.γ₁ * x (.inl 0) + P.γ₂ * x (.inl 1) + P.γ₃ * x (.inr 2) := by
      rw [hA₁, hI₁] at eR
      linarith
    rw [mul_comm] at this
    rw [this, hA, hI, hQx, recoveryShare]
    ring
  have hNx : totalPopulation x = x (.inr 0) * (1 + P.σ / P.μ + f * infectedResidence P) := by
    have e : totalPopulation x = x (.inl 0) + x (.inl 1) + x (.inl 2) + x (.inl 3) +
        x (.inr 0) + x (.inr 1) + x (.inr 2) + x (.inr 3) := by
      simp only [totalPopulation, Fintype.sum_sum_type, Fin.sum_univ_four]
      ring
    rw [e, hA, hI, hA₁, hI₁, hVx, hQx, hRx, infectedResidence]
    ring
  have hfD : f * infectedResidence P = endemicForce P * infectedResidence P := by
    rw [endemicForce_mul_infectedResidence hP hρ]
    have := hNx.symm.trans hN
    have h' : 1 + P.σ / P.μ + f * infectedResidence P = P.β * unvaccinatedInfectiousness P := by
      apply mul_left_cancel₀ hS.ne'
      linarith
    linarith
  have hfL : f = endemicForce P := mul_right_cancel₀ hD.ne' hfD
  have hSx : x (.inr 0) = endemicSusceptible P := by
    rw [endemicSusceptible, ← hfL, eq_div_iff (by linarith [hP.σ_nonneg])]
    linarith
  funext i
  rcases i with i | i <;> fin_cases i
  · simp only [endemicState, Sum.elim_inl, Matrix.cons_val, Fin.zero_eta, Fin.isValue]
    rw [hA, hfL, hSx]
  · simp only [endemicState, Sum.elim_inl, Matrix.cons_val, Fin.mk_one, Fin.isValue]
    rw [hI, hfL, hSx]
  · simpa [endemicState] using hA₁
  · simpa [endemicState] using hI₁
  · simpa [endemicState] using hSx
  · simp only [endemicState, Sum.elim_inr, Matrix.cons_val, Fin.mk_one, Fin.isValue]
    rw [hVx, hSx]
  · simp only [endemicState, Sum.elim_inr, Matrix.cons_val, Fin.reduceFinMk, Fin.isValue]
    rw [hQx, hfL, hSx]
  · simp only [endemicState, Sum.elim_inr, Matrix.cons_val, Fin.reduceFinMk, Fin.isValue]
    rw [hRx, hfL, hSx]


/-- **The endemic state is nonnegative.** For admissible parameters with `R₀ > 1`, every
entry of `endemicState P` is nonnegative.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Section 3, Eq. (25). -/
private theorem endemicState_nonneg (hP : P.Valid) (h : 1 < reproductionNumber P)
    (i : Fin 4 ⊕ Fin 4) : 0 ≤ endemicState P i := by
  obtain ⟨h1, h2, -, -, h5⟩ := k_pos hP
  obtain ⟨hD, ht1, ht3, -⟩ := durable_facts hP
  have hμ := hP.μ_pos
  have hσμ : 0 < P.σ + P.μ := add_pos_of_nonneg_of_pos hP.σ_nonneg hP.μ_pos
  have hL : 0 < endemicForce P :=
    div_pos (mul_pos hσμ (by linarith)) (mul_pos hμ hD)
  have hS : 0 < endemicSusceptible P := div_pos hP.Λ_pos (by linarith [hP.σ_nonneg])
  have e1 : 0 ≤ 1 - P.η := sub_nonneg.2 hP.η_le_one
  have := hP.η_nonneg; have := hP.σ_nonneg
  rcases i with i | i <;> fin_cases i <;>
    simp only [endemicState, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Fin.isValue, le_refl] <;> positivity

/-- **The endemic state carries infection.** For admissible parameters with `ρ = 1` and
`R₀ > 1`, the infectious load of `endemicState P` is positive.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Section 3, Eq. (25). -/
private theorem infectiousLoad_endemicState_pos (hP : P.Valid) (hρ : P.ρ = 1)
    (h : 1 < reproductionNumber P) : 0 < infectiousLoad P (endemicState P) := by
  obtain ⟨hD, -, -, hc⟩ := durable_facts hP
  have hμ := hP.μ_pos
  have hσμ : 0 < P.σ + P.μ := add_pos_of_nonneg_of_pos hP.σ_nonneg hP.μ_pos
  have hL : 0 < endemicForce P :=
    div_pos (mul_pos hσμ (by linarith)) (mul_pos hμ hD)
  have hS : 0 < endemicSusceptible P := div_pos hP.Λ_pos (by linarith [hP.σ_nonneg])
  have hc' : 0 < unvaccinatedInfectiousness P := by
    rw [reproductionNumber_of_perfect hρ] at h
    have h' := (lt_div_iff₀ hσμ).1 h
    rcases lt_or_eq_of_le hc with hc | hc
    · exact hc
    · rw [← hc] at h'
      linarith
  have e : infectiousLoad P (endemicState P) =
      endemicForce P * endemicSusceptible P * unvaccinatedInfectiousness P := by
    simp only [infectiousLoad, endemicState, unvaccinatedInfectiousness, Sum.elim_inl,
      Matrix.cons_val]
    ring
  rw [e]
  positivity

/-- **Existence of an endemic equilibrium.** For admissible parameters with `ρ = 1` and
`ω = 0`, a nonnegative equilibrium with positive infectious load exists iff `R₀ > 1`.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Section 3, discussion before Eq. (25). -/
theorem exists_endemic_iff (hP : P.Valid) (hρ : P.ρ = 1) (hω : P.ω = 0) :
    (∃ x : Fin 4 ⊕ Fin 4 → ℝ, (∀ i, 0 ≤ x i) ∧ field P x = 0 ∧ 0 < infectiousLoad P x) ↔
      1 < reproductionNumber P :=
  ⟨fun ⟨_, hx0, hx, hl⟩ => one_lt_reproductionNumber_of_perfect hP hρ hx0 hx hl,
    fun h => ⟨endemicState P, endemicState_nonneg hP h, field_endemicState hP hρ hω h,
      infectiousLoad_endemicState_pos hP hρ h⟩⟩

/-- **Vaccination lowers the endemic symptomatic level.** For admissible parameters with
`ρ = 1`, `η < 1`, `σ > 0` and `R₀ > 1`, the `I` entry of `endemicState P` is smaller than the
`I` entry of `endemicState` at `σ = 0`.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Section 3, Theorem 3.10. -/
theorem endemicState_infected_lt (hP : P.Valid) (hρ : P.ρ = 1) (hη : P.η < 1)
    (hσ : 0 < P.σ) (h : 1 < reproductionNumber P) :
    endemicState P (.inl 1) < endemicState { P with σ := 0 } (.inl 1) := by
  obtain ⟨hD, -, -, -⟩ := durable_facts hP
  have h2 := (k_pos hP).2.1
  have hμ := hP.μ_pos
  have hσμ : 0 < P.σ + P.μ := by linarith
  set P₀ : Params := { P with σ := 0 } with hP₀
  have hD₀ : infectedResidence P₀ = infectedResidence P := rfl
  have hR₀ : reproductionNumber P₀ = P.β * P.μ * unvaccinatedInfectiousness P / P.μ :=
    by rw [reproductionNumber_of_perfect (P := P₀) hρ, zero_add]; rfl
  have hR : reproductionNumber P = P.β * P.μ * unvaccinatedInfectiousness P / (P.σ + P.μ) :=
    reproductionNumber_of_perfect hρ
  set L := endemicForce P with hLdef
  set L₀ := endemicForce P₀ with hL₀def
  have hL : 0 < L := div_pos (mul_pos hσμ (by linarith)) (mul_pos hμ hD)
  have hdiff : L₀ = L + P.σ / (P.μ * infectedResidence P) := by
    rw [hL₀def, hLdef, endemicForce, endemicForce, hD₀, hR₀, hR, show P₀.σ = 0 from rfl,
      show P₀.μ = P.μ from rfl]
    field_simp
    ring
  have hLL₀ : L < L₀ := by
    rw [hdiff]
    have : 0 < P.σ / (P.μ * infectedResidence P) := div_pos hσ (mul_pos hμ hD)
    linarith
  have hL₀ : 0 < L₀ := lt_trans hL hLL₀
  have e1 : endemicState P (.inl 1) = (1 - P.η) / P.k₂ * P.Λ * (L / (L + P.σ + P.μ)) := by
    simp only [endemicState, Sum.elim_inl, Matrix.cons_val, endemicSusceptible, ← hLdef]
    ring
  have e0 : endemicState P₀ (.inl 1) = (1 - P.η) / P.k₂ * P.Λ * (L₀ / (L₀ + 0 + P.μ)) := by
    simp only [endemicState, Sum.elim_inl, Matrix.cons_val, endemicSusceptible, ← hL₀def]
    rw [show P₀.η = P.η from rfl, show P₀.Λ = P.Λ from rfl, show P₀.σ = 0 from rfl,
      show P₀.μ = P.μ from rfl, show P₀.k₂ = P.k₂ from rfl]
    ring
  rw [e1, e0]
  have hc : 0 < (1 - P.η) / P.k₂ * P.Λ := by
    have : 0 < 1 - P.η := by linarith
    exact mul_pos (div_pos this h2) hP.Λ_pos
  refine mul_lt_mul_of_pos_left ?_ hc
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-! ### A leaky vaccine: two endemic equilibria below the threshold -/

/-- **Parameters with two endemic equilibria and `R₀ < 1`.** `Λ = 2`, `μ = 1/20`, `σ = 3`,
`ρ = 3/4`, `ω = 1/5`, `φ = 1/15`, `β = 19777/1848`, `ν = 2/3`, `ν₁ = 1/20`,
`κ = 1583/98885`, `η = 1/4`, `ϕ = 1/3`, `θ = 1/10`, `θ₁ = 1/5`, `ε = 1/10`, `ε₁ = 1/5`,
`γ₁ = 1/10`, `γ₂ = 1/20`, `γ₃ = 1/6`, `γ₄ = 1/3`, `γ₅ = 1/2`, `δ = 1/20`, `δ₁ = 1`.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Section 2, Eq. (11) (an instance of that
model). -/
noncomputable def bistableParams : Params where
  Λ := 2
  μ := 1 / 20
  σ := 3
  ρ := 3 / 4
  ω := 1 / 5
  φ := 1 / 15
  β := 19777 / 1848
  ν := 2 / 3
  ν₁ := 1 / 20
  κ := 1583 / 98885
  η := 1 / 4
  ϕ := 1 / 3
  θ := 1 / 10
  θ₁ := 1 / 5
  ε := 1 / 10
  ε₁ := 1 / 5
  γ₁ := 1 / 10
  γ₂ := 1 / 20
  γ₃ := 1 / 6
  γ₄ := 1 / 3
  γ₅ := 1 / 2
  δ := 1 / 20
  δ₁ := 1

/-- **The lower endemic equilibrium of `bistableParams`.** The state
`(A, I, A₁, I₁ | S, V, Q, R) = (1/6, 1/2, 16/21, 32/63 | 2/3, 64/3, 101/84, 3)`, with force of
infection `1/4`.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Section 3, Eq. (18) (an equilibrium of that
instance). -/
noncomputable def lowerEndemicState : Fin 4 ⊕ Fin 4 → ℝ :=
  Sum.elim ![1 / 6, 1 / 2, 16 / 21, 32 / 63] ![2 / 3, 64 / 3, 101 / 84, 3]

/-- **The upper endemic equilibrium of `bistableParams`.** The state with
`A = 2000/2109`, `I = 2000/703`, `A₁ = 16960/14763`, `I₁ = 33920/44289`, `S = 1000/2109`,
`V = 8480/2109`, `Q = 42200/14763` and `R = 4160/703`, with force of infection `2`.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Section 3, Eq. (18) (an equilibrium of that
instance). -/
noncomputable def upperEndemicState : Fin 4 ⊕ Fin 4 → ℝ :=
  Sum.elim ![2000 / 2109, 2000 / 703, 16960 / 14763, 33920 / 44289]
    ![1000 / 2109, 8480 / 2109, 42200 / 14763, 4160 / 703]

/-- **`bistableParams` is admissible.**

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Section 2, Table 1. -/
theorem bistableParams_valid : bistableParams.Valid := by
  constructor <;> norm_num [bistableParams]

/-- **The reproduction number of `bistableParams`.** `R₀ = 1613/2196 < 1`.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Section 3, Eq. (16). -/
theorem reproductionNumber_bistableParams :
    reproductionNumber bistableParams = 1613 / 2196 := by
  norm_num [reproductionNumber, bistableParams, Params.k₁, Params.k₂, Params.k₃, Params.k₄]

/-- **Force of infection at the lower endemic state.** It equals `1/4`.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Section 2, Eq. (2). -/
private theorem forceOfInfection_lowerEndemicState :
    forceOfInfection bistableParams lowerEndemicState = 1 / 4 := by
  norm_num [forceOfInfection, infectiousLoad, totalPopulation, Fintype.sum_sum_type,
    Fin.sum_univ_four, lowerEndemicState, bistableParams]

/-- **Force of infection at the upper endemic state.** It equals `2`.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Section 2, Eq. (2). -/
private theorem forceOfInfection_upperEndemicState :
    forceOfInfection bistableParams upperEndemicState = 2 := by
  norm_num [forceOfInfection, infectiousLoad, totalPopulation, Fintype.sum_sum_type,
    Fin.sum_univ_four, upperEndemicState, bistableParams]

/-- **The lower endemic state is an equilibrium.** `field bistableParams lowerEndemicState = 0`.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Section 3, Eq. (18). -/
theorem field_lowerEndemicState : field bistableParams lowerEndemicState = 0 := by
  funext i
  rcases i with i | i <;> fin_cases i <;>
    simp only [field, forceOfInfection_lowerEndemicState] <;>
    norm_num [lowerEndemicState, bistableParams, Params.k₁, Params.k₂, Params.k₃, Params.k₄,
      Params.k₅]

/-- **The upper endemic state is an equilibrium.** `field bistableParams upperEndemicState = 0`.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Section 3, Eq. (18). -/
theorem field_upperEndemicState : field bistableParams upperEndemicState = 0 := by
  funext i
  rcases i with i | i <;> fin_cases i <;>
    simp only [field, forceOfInfection_upperEndemicState] <;>
    norm_num [upperEndemicState, bistableParams, Params.k₁, Params.k₂, Params.k₃, Params.k₄,
      Params.k₅]

/-- **Two endemic equilibria below the threshold.** There are admissible parameters with `ρ < 1`
and `R₀ < 1` with two distinct equilibria whose entries are all positive.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Section 3, Theorem 3.5 (3) and Remark 3.6. -/
theorem exists_two_endemic_of_reproductionNumber_lt_one :
    ∃ P : Params, P.Valid ∧ P.ρ < 1 ∧ reproductionNumber P < 1 ∧
      ∃ x y : Fin 4 ⊕ Fin 4 → ℝ, x ≠ y ∧ (∀ i, 0 < x i) ∧ (∀ i, 0 < y i) ∧
        field P x = 0 ∧ field P y = 0 := by
  refine ⟨bistableParams, bistableParams_valid, by norm_num [bistableParams], by
    rw [reproductionNumber_bistableParams]; norm_num, lowerEndemicState, upperEndemicState,
    ?_, ?_, ?_, field_lowerEndemicState, field_upperEndemicState⟩
  · intro h
    have := congrFun h (.inr 0)
    norm_num [lowerEndemicState, upperEndemicState] at this
  · intro i
    rcases i with i | i <;> fin_cases i <;> norm_num [lowerEndemicState]
  · intro i
    rcases i with i | i <;> fin_cases i <;> norm_num [upperEndemicState]

end Domains.Biology.Epidemiology.LeakyVaccineBackwardBifurcation
