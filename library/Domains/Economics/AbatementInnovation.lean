/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Abatement sector with endogenous innovation

In the model of Gerlagh, Kverndokk and Rosendahl, emissions are benchmark emissions minus
abatement, a stock pollutant accumulates them, and abatement is produced from a flow input and
equipment varieties whose number, the state of knowledge, grows through research. A carbon tax
induces a market equilibrium of the abatement sector; a social planner minimizes the discounted
costs of abatement and damages. The abatement sector is *maturing* when its expenditure is positive
and the expenditure growth factor does not increase.

Time is discrete, `t = 1, 2, …`. Paths are sequences indexed by `ℕ`, with the initial pollution
stock `S₀` and knowledge stock `H₀` at index `0` and the conditions of the model asked for
`t ≥ 1`.

## References

[R. Gerlagh, S. Kverndokk and K. E. Rosendahl, *Optimal timing of climate change policy:
interaction between carbon taxes and innovation externalities* (Section 2, equations (1)–(16),
pp. 373–377, and Section 3.1, equations (17)–(23) and the maturing abatement sector,
pp. 377–379)][gerlagh2009optimal]
-/

@[expose] public section

open scoped Interval

namespace Domains.Economics.AbatementInnovation

/-- **Parameters.** The productivity `B > 0` and the elasticities `0 < α, β, γ < 1` of abatement
production with `α + βγ ≤ 1`, the research elasticity `0 < ψ < 1` of knowledge production, the
depreciation rate `0 < ε < 1` of the pollution stock and the social discount factor
`0 < δ < 1`.

The source takes `B` to be a constant and asks for `δ < 1` and `ε < 1`; positivity of `B`, `δ` and
`ε` is the reading here.

Source: [R. Gerlagh, S. Kverndokk and K. E. Rosendahl, *Optimal timing of climate change policy:
interaction between carbon taxes and innovation externalities* (Section 2.1, p. 374, after
equation (2); Section 2.3, p. 376, after equation (12); Section 3.1, p. 377)][gerlagh2009optimal].
-/
structure Parameters where
  /-- The productivity `B` of abatement production. -/
  B : ℝ
  /-- The elasticity `α` of the flow input. -/
  α : ℝ
  /-- The elasticity `β` of each equipment variety. -/
  β : ℝ
  /-- The elasticity `γ` of the equipment aggregate. -/
  γ : ℝ
  /-- The research elasticity `ψ` of knowledge production. -/
  ψ : ℝ
  /-- The depreciation rate `ε` of the pollution stock. -/
  ε : ℝ
  /-- The social discount factor `δ`. -/
  δ : ℝ
  B_pos : 0 < B
  α_pos : 0 < α
  α_lt_one : α < 1
  β_pos : 0 < β
  β_lt_one : β < 1
  γ_pos : 0 < γ
  γ_lt_one : γ < 1
  α_add_βγ_le_one : α + β * γ ≤ 1
  ψ_pos : 0 < ψ
  ψ_lt_one : ψ < 1
  ε_pos : 0 < ε
  ε_lt_one : ε < 1
  δ_pos : 0 < δ
  δ_lt_one : δ < 1

variable (P : Parameters)

/-! ### Technology -/

/-- **Abatement from varieties.** `A` is the abatement `B Z^α (∫₀^H x_i^β di)^γ` produced from the
flow input `Z` and the nonnegative quantities `x_i` of the equipment varieties `i ∈ [0, H]`, for a
number of varieties `H ≥ 0`, whose powers `x_i^β` are integrable over `[0, H]`. Integrability is
part of the relation, so no value is read off a profile whose integral is undefined.

Source: [R. Gerlagh, S. Kverndokk and K. E. Rosendahl, *Optimal timing of climate change policy:
interaction between carbon taxes and innovation externalities* (Section 2.1, p. 374, equation
(2))][gerlagh2009optimal]; asking `H ≥ 0` and the profile to be nonnegative with integrable `β`
power is the reading here. -/
def IsVarietyAbatement (Z H : ℝ) (x : ℝ → ℝ) (A : ℝ) : Prop :=
  0 ≤ H ∧ (∀ i ∈ Set.Icc 0 H, 0 ≤ x i) ∧
    IntervalIntegrable (fun i => x i ^ P.β) MeasureTheory.volume 0 H ∧
    A = P.B * Z ^ P.α * (∫ i in (0 : ℝ)..H, x i ^ P.β) ^ P.γ

/-- **Abatement.** `A = B Z^α X^{βγ} H^{(1-β)γ}` for the flow input `Z`, the aggregate equipment
input `X`, for `H > 0` used equally across the `H` varieties, and the state of knowledge `H`; the
aggregate formula is extended to `H = 0`.

Source: [R. Gerlagh, S. Kverndokk and K. E. Rosendahl, *Optimal timing of climate change policy:
interaction between carbon taxes and innovation externalities* (Section 2.1, p. 374, equation
(3))][gerlagh2009optimal]. -/
noncomputable def abatement (Z X H : ℝ) : ℝ :=
  P.B * Z ^ P.α * X ^ (P.β * P.γ) * H ^ ((1 - P.β) * P.γ)

/-- For `X ≥ 0` and `H > 0`, with every variety used at `X / H`, abatement from varieties is
abatement from the aggregate `X`.

Source: [R. Gerlagh, S. Kverndokk and K. E. Rosendahl, *Optimal timing of climate change policy:
interaction between carbon taxes and innovation externalities* (Section 2.1, p. 374, from (2) to
(3) with x_i = X/H)][gerlagh2009optimal]; the computation is derived here. -/
theorem isVarietyAbatement_const {Z X H : ℝ} (hX : 0 ≤ X) (hH : 0 < H) :
    IsVarietyAbatement P Z H (fun _ => X / H) (abatement P Z X H) := by
  have hXH : 0 ≤ X / H := div_nonneg hX hH.le
  refine ⟨hH.le, fun _ _ => hXH, intervalIntegrable_const, ?_⟩
  unfold abatement
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    Real.mul_rpow hH.le (Real.rpow_nonneg hXH _), ← Real.rpow_mul hXH,
    Real.div_rpow hX hH.le, mul_assoc (P.B * Z ^ P.α)]
  congr 1
  rw [show (1 - P.β) * P.γ = P.γ - P.β * P.γ by ring, Real.rpow_sub hH]
  field_simp

/-- **Innovation.** For `H_{t-1} ≥ 0` and `0 ≤ r ≤ R_t` with `R_t > 0`, an innovator with research
effort `r` produces `r (H_{t-1} / R_t)^{1-ψ}` new varieties, where `H_{t-1}` is the previous state
of knowledge and `R_t` aggregate research; with no research the output is taken to be zero.

Source: [R. Gerlagh, S. Kverndokk and K. E. Rosendahl, *Optimal timing of climate change policy:
interaction between carbon taxes and innovation externalities* (Section 2.3, p. 376, equation
(12))][gerlagh2009optimal]. -/
noncomputable def innovatorOutput (r Hprev R : ℝ) : ℝ :=
  r * (Hprev / R) ^ (1 - P.ψ)

/-- **Knowledge accumulation.** `H_t = R_t^ψ H_{t-1}^{1-ψ}`.

Source: [R. Gerlagh, S. Kverndokk and K. E. Rosendahl, *Optimal timing of climate change policy:
interaction between carbon taxes and innovation externalities* (Section 2.3, p. 377, equation
(16))][gerlagh2009optimal]. -/
noncomputable def knowledgeNext (R Hprev : ℝ) : ℝ :=
  R ^ P.ψ * Hprev ^ (1 - P.ψ)

/-- **Equipment price.** Each variety is supplied by a one-period patent holder acting as a
monopolist with unit cost. The model uses the monopoly price `p = 1 / β` for positive demand of
constant elasticity; unit cost and monopoly alone do not force it.

Source: [R. Gerlagh, S. Kverndokk and K. E. Rosendahl, *Optimal timing of climate change policy:
interaction between carbon taxes and innovation externalities* (Section 2.2, p. 376, equation
(9))][gerlagh2009optimal]. -/
noncomputable def equipmentPrice : ℝ :=
  1 / P.β

/-! ### Paths -/

/-- **A path of the abatement sector**: for each period, the flow input `Z`, the aggregate
equipment `X`, aggregate research `R`, knowledge `H`, abatement `A` and the pollution stock `S`.

Source: [R. Gerlagh, S. Kverndokk and K. E. Rosendahl, *Optimal timing of climate change policy:
interaction between carbon taxes and innovation externalities* (Section 2, pp. 373–377, the
variables of the model)][gerlagh2009optimal]. -/
structure AbatementPath where
  /-- The flow input `Z_t`. -/
  Z : ℕ → ℝ
  /-- The aggregate equipment input `X_t`. -/
  X : ℕ → ℝ
  /-- Aggregate research effort `R_t`. -/
  R : ℕ → ℝ
  /-- The state of knowledge `H_t`, with the initial stock at index `0`. -/
  H : ℕ → ℝ
  /-- Abatement `A_t`. -/
  A : ℕ → ℝ
  /-- The pollution stock `S_t`, with the initial stock at index `0`. -/
  S : ℕ → ℝ

/-- **Feasible path.** Given benchmark emissions `Y` and the initial stocks `S₀` and `H₀ > 0`: the
inputs are nonnegative, abatement follows the technology, knowledge accumulates, emissions are
`E_t = Y_t - A_t`, and the pollution stock follows `S_t = (1 - ε) S_{t-1} + E_t`, for `t ≥ 1`.

Source: [R. Gerlagh, S. Kverndokk and K. E. Rosendahl, *Optimal timing of climate change policy:
interaction between carbon taxes and innovation externalities* (Section 2, p. 374, equations (1)
and (3); p. 377, equation (16); Section 3.1, p. 377, equation (18))][gerlagh2009optimal];
nonnegativity of the inputs and positivity of the initial number of varieties `H₀` are the
reading here. -/
def IsFeasible (Y : ℕ → ℝ) (S₀ H₀ : ℝ) (p : AbatementPath) : Prop :=
  0 < H₀ ∧ p.S 0 = S₀ ∧ p.H 0 = H₀ ∧
    ∀ t, 1 ≤ t → 0 ≤ p.Z t ∧ 0 ≤ p.X t ∧ 0 ≤ p.R t ∧
      p.A t = abatement P (p.Z t) (p.X t) (p.H t) ∧ p.H t = knowledgeNext P (p.R t) (p.H (t - 1)) ∧
      p.S t = (1 - P.ε) * p.S (t - 1) + (Y t - p.A t)

/-- **Market equilibrium.** For a path `τ` of emission prices (a carbon tax), a feasible path is
a market equilibrium if `Z_t = α τ_t A_t`, `X_t = β² γ τ_t A_t` and `R_t = (1 - β) β γ τ_t A_t`
for `t ≥ 1`: the abatement producer's demand, the demand for equipment at the monopoly price
`1 / β`, and competitive innovation with patents sold at their value.

Source: [R. Gerlagh, S. Kverndokk and K. E. Rosendahl, *Optimal timing of climate change policy:
interaction between carbon taxes and innovation externalities* (Section 2, pp. 375–377,
equations (5), (10) and (15), which with (3) and (16) are the five equations of the
equilibrium)][gerlagh2009optimal]. -/
def IsMarketEquilibrium (Y : ℕ → ℝ) (S₀ H₀ : ℝ) (τ : ℕ → ℝ) (p : AbatementPath) : Prop :=
  IsFeasible P Y S₀ H₀ p ∧
    ∀ t, 1 ≤ t → p.Z t = P.α * τ t * p.A t ∧ p.X t = P.β ^ 2 * P.γ * τ t * p.A t ∧
      p.R t = (1 - P.β) * P.β * P.γ * τ t * p.A t

/-! ### First best -/

/-- **Damage function.** `D` is twice differentiable with `D(S₀) ≥ 0`, `D' > 0` and `D'' > 0`.

Source: [R. Gerlagh, S. Kverndokk and K. E. Rosendahl, *Optimal timing of climate change policy:
interaction between carbon taxes and innovation externalities* (Section 3.1, p. 377, after
equation (18))][gerlagh2009optimal]. -/
def IsDamageFunction (D : ℝ → ℝ) (S₀ : ℝ) : Prop :=
  Differentiable ℝ D ∧ Differentiable ℝ (deriv D) ∧ 0 ≤ D S₀ ∧ (∀ S, 0 < deriv D S) ∧
    ∀ S, 0 < deriv (deriv D) S

/-- **Planner's cost.** `c` is the present value `∑_{t ≥ 1} δ^{t-1} [Z_t + R_t + X_t + D(S_t)]`
of abatement costs and damages along a path, the series summing to `c`.

Source: [R. Gerlagh, S. Kverndokk and K. E. Rosendahl, *Optimal timing of climate change policy:
interaction between carbon taxes and innovation externalities* (Section 3.1, p. 377, equation
(17))][gerlagh2009optimal]; asking the series to have a sum is the reading here. -/
def HasPlannerCost (D : ℝ → ℝ) (p : AbatementPath) (c : ℝ) : Prop :=
  HasSum (fun t : ℕ => P.δ ^ t * (p.Z (t + 1) + p.R (t + 1) + p.X (t + 1) + D (p.S (t + 1)))) c

/-- **First best.** A feasible path whose planner's cost is at most that of every feasible path
with a planner's cost.

Source: [R. Gerlagh, S. Kverndokk and K. E. Rosendahl, *Optimal timing of climate change policy:
interaction between carbon taxes and innovation externalities* (Section 3.1, p. 377, the planner
minimizes (17) subject to (1), (3), (16) and (18))][gerlagh2009optimal]. -/
def IsFirstBest (D : ℝ → ℝ) (Y : ℕ → ℝ) (S₀ H₀ : ℝ) (p : AbatementPath) : Prop :=
  IsFeasible P Y S₀ H₀ p ∧ ∃ c, HasPlannerCost P D p c ∧
    ∀ (q : AbatementPath) (c' : ℝ), IsFeasible P Y S₀ H₀ q → HasPlannerCost P D q c' → c ≤ c'

/-- **First-order conditions of the first best.** With `θ_t` the shadow price of emissions (the
Pigouvian tax) and `η_t` that of knowledge, for `t ≥ 1`: `Z_t = α θ_t A_t`, `X_t = β γ θ_t A_t`,
`R_t = ψ η_t H_t`, `η_t H_t = δ (1 - ψ) η_{t+1} H_{t+1} + (1 - β) γ θ_t A_t` and
`θ_t = D'(S_t) + δ (1 - ε) θ_{t+1}`.

Source: [R. Gerlagh, S. Kverndokk and K. E. Rosendahl, *Optimal timing of climate change policy:
interaction between carbon taxes and innovation externalities* (Section 3.1, p. 377, equations
(19)–(23))][gerlagh2009optimal]. -/
def IsFirstBestFOC (D : ℝ → ℝ) (θ η : ℕ → ℝ) (p : AbatementPath) : Prop :=
  ∀ t, 1 ≤ t → p.Z t = P.α * θ t * p.A t ∧ p.X t = P.β * P.γ * θ t * p.A t ∧
    p.R t = P.ψ * η t * p.H t ∧
    η t * p.H t = P.δ * (1 - P.ψ) * η (t + 1) * p.H (t + 1) + (1 - P.β) * P.γ * θ t * p.A t ∧
    θ t = deriv D (p.S t) + P.δ * (1 - P.ε) * θ (t + 1)

/-! ### Maturing abatement sector -/

/-- **Expenditure growth factor** `φ_t = τ_{t+1} A_{t+1} / (τ_t A_t)` of the abatement sector.

Source: [R. Gerlagh, S. Kverndokk and K. E. Rosendahl, *Optimal timing of climate change policy:
interaction between carbon taxes and innovation externalities* (Section 3.1, p. 379, the
abatement expenditure growth factor)][gerlagh2009optimal]. -/
noncomputable def expenditureGrowth (τ A : ℕ → ℝ) (t : ℕ) : ℝ :=
  τ (t + 1) * A (t + 1) / (τ t * A t)

/-- **Maturing abatement sector.** Abatement expenditure `τ_t A_t` is positive and the expenditure
growth factor is non-increasing: `φ_t ≥ φ_{t+1}` for every period `t ≥ 1`.

The source asks this for all `t ≥ 0`; its periods start at `t = 1`, where the factor is first
defined, so the condition is asked from there. The growth factor is defined for positive
expenditure; asking it is the reading here.

Source: [R. Gerlagh, S. Kverndokk and K. E. Rosendahl, *Optimal timing of climate change policy:
interaction between carbon taxes and innovation externalities* (Section 3.1, p. 379, the maturing
abatement sector, defined by nonincreasing expenditure ratios)][gerlagh2009optimal]; asking positive
expenditure is the reading here. -/
def IsMaturing (τ A : ℕ → ℝ) : Prop :=
  ∀ t, 1 ≤ t → 0 < τ t * A t ∧ expenditureGrowth τ A (t + 1) ≤ expenditureGrowth τ A t

end Domains.Economics.AbatementInnovation
