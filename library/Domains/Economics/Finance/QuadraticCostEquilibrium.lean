/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BSDE

/-!
# A two-agent mean–variance market with quadratic trading costs

On a probability space carrying a real Brownian motion `W` with its augmented filtration and a
horizon `T`, a safe asset has price `1` and a risky asset has price
`S_t = S₀ + ∫_0^t μ_u du + ∫_0^t σ_u dW_u`, whose initial value `S₀`, expected returns `μ` and
volatility `σ` are determined in equilibrium, with terminal value an exogenous `F_T`-measurable
random variable. Two agents with risk aversions `γ₁, γ₂ > 0`, cumulative random endowments
`dYⁿ = βⁿ dW` and initial positions `x₁ + x₂ = s`, the supply of the risky asset, trade either
without frictions, choosing positions, or with a quadratic cost `λ/2` on their trading rate,
choosing rates. A price process is a Radner equilibrium if it has a market price of risk in `H²`,
matches the terminal value and admits optimal strategies that clear the market at all times.

The repository's Itô integral `ProbabilityTheory.itoIntegral` is the `L²` integral, so the
volatility of an equilibrium price is taken in `H²`. Expectations and time integrals are
Bochner integrals, which are `0` for a function that is not integrable. When `μ = σ κ` with
`κ ∈ H²`, the integrands of the objectives are integrable for admissible strategies, since then
`μ φ = κ (σ φ)` is a product of two `H²` processes (the source's footnote to (2.3)).

## Main definitions

* `IsHTwo`: the class `H²` of progressive processes with `E ∫_0^T X_t² dt < ∞`.
* `TwoAgentEconomy`: the exogenous primitives of the model.
* `harmonicRiskAversion`: `γ̄ = γ₁ γ₂ / (γ₁ + γ₂)`.
* `riskyPrice`: the price `S₀ + ∫ μ dt + ∫ σ dW`.
* `frictionlessObjective`, `IsFrictionlessAdmissible`, `IsFrictionlessOptimal`: the frictionless
  problem.
* `positionOfRate`, `costObjective`, `IsCostAdmissible`, `IsCostOptimal`: the problem with
  quadratic costs.
* `IsRadnerEquilibrium`, `IsRadnerEquilibriumWithCosts`: the two notions of equilibrium.

## References

* [M. Herdegen, J. Muhle-Karbe and D. Possamaï, *Equilibrium asset pricing with transaction
  costs* (§1 Notations, §2, (2.1)–(2.4), §4.1, Definition 4.1, §4.2,
  pp. 3–8)][herdegen2021equilibrium]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory MathlibExt.Probability.BSDE
open scoped NNReal ENNReal

namespace Domains.Economics.Finance.QuadraticCostEquilibrium

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **The class `H²`.** A real process `X`, indexed by all times `t ≥ 0`, belongs to `H²` for the
horizon `T` if it is progressively measurable for the filtration `F` at every time `t ≥ 0` and
`E[∫_0^T X_t² dt] < ∞` under `P`. Only the energy is restricted to `[0, T]`: the values after `T`
must be progressive too.

Source: [M. Herdegen, J. Muhle-Karbe and D. Possamaï, *Equilibrium asset pricing with transaction
costs* (§1, Notations, p. 3)][herdegen2021equilibrium], the space `ℍᵖ` for `p = 2`. The
index set `t ≥ 0` used here is that of the repository's backward stochastic differential
equations. -/
def IsHTwo (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (T : ℝ≥0) (X : ℝ≥0 → Ω → ℝ) : Prop :=
  IsProgressive F X ∧ ∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) T, ‖X u.toNNReal ω‖ₑ ^ 2) ∂P ≠ ∞

/-- **Exogenous primitives of the two-agent market.** On a filtered probability space with
filtration `F`: a horizon `T`, the supply `s ∈ ℝ` of the risky asset, its terminal value `𝔖`, an
`F_T`-measurable random variable, and, for each agent `n` of `Fin 2` (the source's agents `1` and
`2` are `0` and `1` here), a risk aversion `γ n > 0`, an endowment volatility `β n ∈ H²` (the
agent's cumulative random endowment has `dYⁿ_t = βⁿ_t dW_t` and enters the objectives only
through `β n`) and an initial position `x n`, with `x 0 + x 1 = s`.

Source: [M. Herdegen, J. Muhle-Karbe and D. Possamaï, *Equilibrium asset pricing with transaction
costs* (§2.1–§2.2, (2.2), p. 4)][herdegen2021equilibrium]. -/
structure TwoAgentEconomy (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) where
  /-- The horizon. -/
  T : ℝ≥0
  /-- The supply of the risky asset. -/
  supply : ℝ
  /-- The terminal value of the risky asset. -/
  terminal : Ω → ℝ
  /-- The terminal value is `F_T`-measurable. -/
  measurable_terminal : Measurable[F T] terminal
  /-- The risk aversions. -/
  γ : Fin 2 → ℝ
  /-- Each risk aversion is positive. -/
  γ_pos : ∀ n, 0 < γ n
  /-- The volatilities of the cumulative random endowments. -/
  β : Fin 2 → ℝ≥0 → Ω → ℝ
  /-- Each endowment volatility is in `H²`. -/
  isHTwo_β : ∀ n, IsHTwo P F T (β n)
  /-- The initial positions in the risky asset. -/
  x : Fin 2 → ℝ
  /-- The initial positions clear the market. -/
  x_add : x 0 + x 1 = supply

/-- **Harmonic risk aversion.** For risk aversions `γ₁, γ₂ > 0`, the aggregate risk aversion
`γ̄ = γ₁ γ₂ / (γ₁ + γ₂)`.

Source: [M. Herdegen, J. Muhle-Karbe and D. Possamaï, *Equilibrium asset pricing with transaction
costs* (§4.1, p. 7)][herdegen2021equilibrium], the definition of `γ̄`. -/
noncomputable def harmonicRiskAversion {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
    (E : TwoAgentEconomy P F) : ℝ :=
  E.γ 0 * E.γ 1 / (E.γ 0 + E.γ 1)

/-- **Price of the risky asset.** For a Brownian motion `W`, an initial value `S₀`, expected
returns `μ` and volatility `σ`, set `S_t = S₀ + ∫_0^t μ_u du + ∫_0^t σ_u dW_u`. Under the
integrability and filtration hypotheses of `IsRadnerEquilibrium`, this represents the integrated
price equation on `[0,T]`. The stochastic integral is the repository's `L²` Itô integral
`ProbabilityTheory.itoIntegral`.

Source: [M. Herdegen, J. Muhle-Karbe and D. Possamaï, *Equilibrium asset pricing with transaction
costs* (§2.1, (2.1), p. 4)][herdegen2021equilibrium]. -/
noncomputable def riskyPrice (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (S₀ : ℝ)
    (μ σ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  S₀ + (∫ u in (0 : ℝ)..t, μ u.toNNReal ω) + itoIntegral P F W σ t ω

/-- **Frictionless mean–variance objective.** For a horizon `T`, expected returns `μ`, volatility
`σ`, an endowment volatility `β`, a risk aversion `γ` and a position process `φ`,
`J(φ) = E[∫_0^T (μ_t φ_t - (γ/2) (σ_t φ_t + β_t)²) dt]`.

Source: [M. Herdegen, J. Muhle-Karbe and D. Possamaï, *Equilibrium asset pricing with transaction
costs* (§2.3, (2.3), p. 4)][herdegen2021equilibrium], the second form of the goal functional. -/
noncomputable def frictionlessObjective (P : Measure Ω) (T : ℝ≥0) (μ σ β : ℝ≥0 → Ω → ℝ)
    (γ : ℝ) (φ : ℝ≥0 → Ω → ℝ) : ℝ :=
  ∫ ω, (∫ t in (0 : ℝ)..T, (μ t.toNNReal ω * φ t.toNNReal ω -
    γ / 2 * (σ t.toNNReal ω * φ t.toNNReal ω + β t.toNNReal ω) ^ 2)) ∂P

/-- **Admissible frictionless strategy.** A position process `φ` is admissible for initial position
`x` and volatility `σ` if it is progressively measurable, starts at `φ_0 = x` and `σ φ ∈ H²`.

Source: [M. Herdegen, J. Muhle-Karbe and D. Possamaï, *Equilibrium asset pricing with transaction
costs* (§2.3, p. 4)][herdegen2021equilibrium]. The source states progressive measurability of
the strategy only through `φ σ ∈ ℍ²`; here `φ` itself is required to be progressive. -/
def IsFrictionlessAdmissible (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (T : ℝ≥0) (σ : ℝ≥0 → Ω → ℝ)
    (x : ℝ) (φ : ℝ≥0 → Ω → ℝ) : Prop :=
  IsProgressive F φ ∧ (∀ ω, φ 0 ω = x) ∧ IsHTwo P F T (fun t ω ↦ σ t ω * φ t ω)

/-- **Optimal frictionless strategy.** For agent `n` of an economy `E`, expected returns `μ` and
volatility `σ`, a position process `φ` is optimal if it is admissible for the agent's initial
position and maximises the frictionless objective with the agent's risk aversion and endowment
volatility among all admissible position processes.

Source: [M. Herdegen, J. Muhle-Karbe and D. Possamaï, *Equilibrium asset pricing with transaction
costs* (§2.3, (2.3), p. 4)][herdegen2021equilibrium]. The source poses (2.3) under `μ = σ κ` with
`κ ∈ H²`, which both equilibria require; then the integrand is integrable for every admissible
strategy. -/
def IsFrictionlessOptimal {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} (E : TwoAgentEconomy P F)
    (μ σ : ℝ≥0 → Ω → ℝ) (n : Fin 2) (φ : ℝ≥0 → Ω → ℝ) : Prop :=
  IsFrictionlessAdmissible P F E.T σ (E.x n) φ ∧
    ∀ ψ, IsFrictionlessAdmissible P F E.T σ (E.x n) ψ →
      frictionlessObjective P E.T μ σ (E.β n) (E.γ n) ψ ≤
        frictionlessObjective P E.T μ σ (E.β n) (E.γ n) φ

/-- **Position of a trading rate.** For an initial position `x` and a trading rate `φ̇`, the
position `φ_t = x + ∫_0^t φ̇_u du`.

Source: [M. Herdegen, J. Muhle-Karbe and D. Possamaï, *Equilibrium asset pricing with transaction
costs* (§2.4, p. 5)][herdegen2021equilibrium]. -/
noncomputable def positionOfRate (x : ℝ) (φdot : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  x + ∫ u in (0 : ℝ)..t, φdot u.toNNReal ω

/-- **Mean–variance objective with quadratic trading costs.** For a horizon `T`, expected returns
`μ`, volatility `σ`, an endowment volatility `β`, a risk aversion `γ`, a cost parameter `λ`, an
initial position `x` and a trading rate `φ̇` with position `φ = x + ∫_0^· φ̇_u du`,
`J_λ(φ̇) = E[∫_0^T (μ_t φ_t - (γ/2) (σ_t φ_t + β_t)² - (λ/2) φ̇_t²) dt]`.

Source: [M. Herdegen, J. Muhle-Karbe and D. Possamaï, *Equilibrium asset pricing with transaction
costs* (§2.4, (2.4), p. 5)][herdegen2021equilibrium]. -/
noncomputable def costObjective (P : Measure Ω) (T : ℝ≥0) (μ σ β : ℝ≥0 → Ω → ℝ) (γ costParam x : ℝ)
    (φdot : ℝ≥0 → Ω → ℝ) : ℝ :=
  ∫ ω, (∫ t in (0 : ℝ)..T, (μ t.toNNReal ω * positionOfRate x φdot t.toNNReal ω -
    γ / 2 * (σ t.toNNReal ω * positionOfRate x φdot t.toNNReal ω + β t.toNNReal ω) ^ 2 -
      costParam / 2 * φdot t.toNNReal ω ^ 2)) ∂P

/-- **Admissible trading rate.** A trading rate `φ̇` is admissible for initial position `x` and
volatility `σ` if `φ̇ ∈ H²` and its position `φ = x + ∫_0^· φ̇_u du` satisfies `σ φ ∈ H²`.

Source: [M. Herdegen, J. Muhle-Karbe and D. Possamaï, *Equilibrium asset pricing with transaction
costs* (§2.4, p. 5)][herdegen2021equilibrium]. -/
def IsCostAdmissible (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (T : ℝ≥0) (σ : ℝ≥0 → Ω → ℝ) (x : ℝ)
    (φdot : ℝ≥0 → Ω → ℝ) : Prop :=
  IsHTwo P F T φdot ∧ IsHTwo P F T (fun t ω ↦ σ t ω * positionOfRate x φdot t ω)

/-- **Optimal trading rate with quadratic costs.** For agent `n` of an economy `E`, a cost
parameter `λ`, expected returns `μ` and volatility `σ`, a trading rate `φ̇` is optimal if it is
admissible for the agent's initial position and maximises the objective with quadratic costs,
with the agent's risk aversion, endowment volatility and initial position, among all admissible
trading rates.

Source: [M. Herdegen, J. Muhle-Karbe and D. Possamaï, *Equilibrium asset pricing with transaction
costs* (§2.4, (2.4), p. 5)][herdegen2021equilibrium]. The source poses (2.4) under `μ = σ κ` with
`κ ∈ H²`, which both equilibria require; then the integrand is integrable for every admissible
trading rate. -/
def IsCostOptimal {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} (E : TwoAgentEconomy P F)
    (costParam : ℝ) (μ σ : ℝ≥0 → Ω → ℝ) (n : Fin 2) (φdot : ℝ≥0 → Ω → ℝ) : Prop :=
  IsCostAdmissible P F E.T σ (E.x n) φdot ∧
    ∀ ψdot, IsCostAdmissible P F E.T σ (E.x n) ψdot →
      costObjective P E.T μ σ (E.β n) (E.γ n) costParam (E.x n) ψdot ≤
        costObjective P E.T μ σ (E.β n) (E.γ n) costParam (E.x n) φdot

/-- **Radner equilibrium without transaction costs.** Let `W` be a real Brownian motion under the
probability measure `P` and `F` its augmented filtration, and let `E` be an economy on
`(Ω, F, P)`. An initial value `S₀`, expected returns `μ` and volatility `σ`, both progressively
measurable with `σ ∈ H²`, form a (Radner) equilibrium if `μ = σ κ` on `[0, T]` for a market price
of risk `κ ∈ H²`, the price `S` of `riskyPrice` satisfies `S_T = 𝔖` almost surely, and the agents'
frictionless problems have optimal positions `φ¹, φ²` with `φ¹_t + φ²_t = s` for all
`t ∈ [0, T]`.

Source: [M. Herdegen, J. Muhle-Karbe and D. Possamaï, *Equilibrium asset pricing with transaction
costs* (§4.1, Definition 4.1, p. 7)][herdegen2021equilibrium]. `P` is a probability measure, as
in the source's probability space. The source requires `μ` and `σ` to
be progressively measurable; `σ ∈ H²` is required here so that the `L²` Itô integral defines the
price. -/
@[nolint unusedArguments]
def IsRadnerEquilibrium (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (W : ℝ≥0 → Ω → ℝ) (E : TwoAgentEconomy P F) (S₀ : ℝ) (μ σ : ℝ≥0 → Ω → ℝ) : Prop :=
  IsBrownianReal W P ∧ IsAugmentedBrownianFiltration P F W ∧
    IsProgressive F μ ∧ IsHTwo P F E.T σ ∧
    (∃ κ, IsHTwo P F E.T κ ∧ ∀ t ≤ E.T, ∀ ω, μ t ω = σ t ω * κ t ω) ∧
    riskyPrice P F W S₀ μ σ E.T =ᵐ[P] E.terminal ∧
    ∃ φ : Fin 2 → ℝ≥0 → Ω → ℝ, (∀ n, IsFrictionlessOptimal E μ σ n (φ n)) ∧
      ∀ t ≤ E.T, ∀ ω, φ 0 t ω + φ 1 t ω = E.supply

/-- **Radner equilibrium with quadratic transaction costs.** With `W`, `F` and the economy `E` as
in `IsRadnerEquilibrium` and a cost parameter `λ > 0`: an initial value `S₀`, expected returns `μ`
and volatility `σ`, both progressively measurable with `σ ∈ H²`, form an equilibrium with
transaction costs if `μ = σ κ` on `[0, T]` for a market price of risk `κ ∈ H²`, the price `S` of
`riskyPrice` satisfies `S_T = 𝔖` almost surely, and the agents' problems with quadratic costs have
optimal trading rates whose positions `φⁿ = xⁿ + ∫_0^· φ̇ⁿ_u du` satisfy `φ¹_t + φ²_t = s` for all
`t ∈ [0, T]`.

Source: [M. Herdegen, J. Muhle-Karbe and D. Possamaï, *Equilibrium asset pricing with transaction
costs* (§4.2, p. 8)][herdegen2021equilibrium]: the notion of Definition 4.1 with the individual
problems (2.4) in place of (2.3). As for `IsRadnerEquilibrium`, `σ ∈ H²` is required here so that
the `L²` Itô integral defines the price. -/
@[nolint unusedArguments]
def IsRadnerEquilibriumWithCosts (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (E : TwoAgentEconomy P F) (costParam S₀ : ℝ)
    (μ σ : ℝ≥0 → Ω → ℝ) : Prop :=
  IsBrownianReal W P ∧ IsAugmentedBrownianFiltration P F W ∧ 0 < costParam ∧
    IsProgressive F μ ∧ IsHTwo P F E.T σ ∧
    (∃ κ, IsHTwo P F E.T κ ∧ ∀ t ≤ E.T, ∀ ω, μ t ω = σ t ω * κ t ω) ∧
    riskyPrice P F W S₀ μ σ E.T =ᵐ[P] E.terminal ∧
    ∃ φdot : Fin 2 → ℝ≥0 → Ω → ℝ, (∀ n, IsCostOptimal E costParam μ σ n (φdot n)) ∧
      ∀ t ≤ E.T, ∀ ω,
        positionOfRate (E.x 0) (φdot 0) t ω + positionOfRate (E.x 1) (φdot 1) t ω = E.supply

end Domains.Economics.Finance.QuadraticCostEquilibrium
