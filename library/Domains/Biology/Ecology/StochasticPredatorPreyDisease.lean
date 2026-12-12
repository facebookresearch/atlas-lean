/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ItoIntegral
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.FieldSimp

/-!
# A stochastic predator–prey model with disease in the predator

Y. Gao, M. Banerjee and T. V. Ta study the prey density `x` and the susceptible and infected
densities `S`, `I` of a generalist predator driven by independent Brownian motions:

`dx = [x(a₁ - b₁x) - a x (S+I)/(b + S + I + x)] dt + σ₁ x dW₁`,
`dS = [S(a₂ - (1/(c+x) + h)(S+I)) - β(S,I) S I + γ I] dt + σ₂ S dW₂`,
`dI = [β(S,I) S I - α I] dt + σ₃ I dW₃`,

with the standard incidence `β(S, I) = β* / (S + I + k)`. Recovered predators return to the
susceptible class at rate `γ`, and `α = γ + α*` is the total removal rate of infected
predators.

## Main definitions

* `Parameters`: the thirteen constants of the model.
* `incidence P S I = β*/(S + I + k)` and `predatorCapacity P x = a₂/(1/(c+x) + h)`.
* `IsSolution`: a strong solution of the system on a filtered probability space, written with
  the repository's Itô integral (`MathlibExt.Probability.ItoIntegral`): each coordinate equals
  its initial value plus the Lebesgue integral of its drift plus the Itô integral of its
  diffusion coefficient, almost surely at every time.
* `IsNonnegativeSolution`, `IsPositiveSolution`: solutions staying in the closed or the open
  positive octant.
* `IsDriverTriple`: three independent Brownian drivers adapted to the filtration, with
  increments independent of the past.

## Main results

* `incidence_mul_le_betaStar`: `β(S,I) S ≤ β*` and `β(S,I) I ≤ β*` for nonnegative densities,
  the bounds the source's estimates rest on.
* `predatorCapacity_mem_Icc`: the predator carrying capacity lies between `a₂c/(1 + hc)` and
  `a₂/h`.
* `gamma_lt_alpha`: the removal rate of infected predators exceeds their recovery rate.

The thresholds for decline and sustainability are stated in
`WantedExt.Biology.Ecology.StochasticPredatorPreyDiseaseWanted`. The source's Borel invariant
measure (its Theorem 5.1) is not stated: on the closed octant it is satisfied by the Dirac
mass at the origin (issue #43380).

## References

* Y. Gao, M. Banerjee and T. V. Ta, "Dynamics of infectious diseases in predator–prey
  populations: A stochastic model, sustainability, and invariant measure", *Mathematics and
  Computers in Simulation* 227 (2025), 103–120,
  <https://doi.org/10.1016/j.matcom.2024.07.031>; preprint arXiv:2306.08752 (2023),
  <https://doi.org/10.48550/arXiv.2306.08752>, Sections 2–4 (global solutions and moments,
  decline of the species, and sustainability).
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

@[expose] public section

namespace Domains.Biology.Ecology.StochasticPredatorPreyDisease

/-- **Parameters of the stochastic predator–prey model with disease in the predator**: the
prey growth `a₁` and self-limitation `b₁`, the predation rate `a` and half-saturation `b`, the
predator growth `a₂` with the prey-dependent capacity constants `c`, `h`, the incidence
constants `β*`, `k`, the recovery rate `γ`, the removal rate `α` of infected predators, and
the three noise intensities.

Source: Y. Gao, M. Banerjee and T. V. Ta, *Math. Comput. Simul.* 227 (2025), Section 2, the
system and its parameters. -/
structure Parameters where
  /-- Intrinsic growth rate of the prey. -/
  a₁ : ℝ
  /-- Self-limitation of the prey. -/
  b₁ : ℝ
  /-- Predation rate. -/
  a : ℝ
  /-- Half-saturation constant of the functional response. -/
  b : ℝ
  /-- Prey-dependence constant of the predator capacity. -/
  c : ℝ
  /-- Density dependence of the predator capacity. -/
  h : ℝ
  /-- Intrinsic growth rate of the predator. -/
  a₂ : ℝ
  /-- Numerator of the standard incidence. -/
  βstar : ℝ
  /-- Saturation constant of the standard incidence. -/
  k : ℝ
  /-- Recovery rate of infected predators. -/
  γ : ℝ
  /-- Total removal rate of infected predators, `α = γ + α*`. -/
  α : ℝ
  /-- Noise intensity of the prey. -/
  σ₁ : ℝ
  /-- Noise intensity of the susceptible predators. -/
  σ₂ : ℝ
  /-- Noise intensity of the infected predators. -/
  σ₃ : ℝ

namespace Parameters

variable (P : Parameters)

/-- **Standard incidence** `β(S, I) = β* / (S + I + k)`.

Source: Y. Gao, M. Banerjee and T. V. Ta, *Math. Comput. Simul.* 227 (2025), Section 2. -/
noncomputable def incidence (S I : ℝ) : ℝ := P.βstar / (S + I + P.k)

/-- **Predator carrying capacity** `a₂ / (1/(c + x) + h)` at prey density `x`.

Source: Y. Gao, M. Banerjee and T. V. Ta, *Math. Comput. Simul.* 227 (2025), Section 2. -/
noncomputable def predatorCapacity (x : ℝ) : ℝ := P.a₂ / (1 / (P.c + x) + P.h)

/-- **The drift of the prey**. -/
noncomputable def preyDrift (x S I : ℝ) : ℝ :=
  x * (P.a₁ - P.b₁ * x) - P.a * x * (S + I) / (P.b + S + I + x)

/-- **The drift of the susceptible predators**. -/
noncomputable def susceptibleDrift (x S I : ℝ) : ℝ :=
  S * (P.a₂ - (1 / (P.c + x) + P.h) * (S + I)) - P.incidence S I * S * I + P.γ * I

/-- **The drift of the infected predators**. -/
noncomputable def infectedDrift (S I : ℝ) : ℝ := P.incidence S I * S * I - P.α * I

end Parameters

/-- **The standing positivity assumptions** of the source: every constant is positive, and the
removal rate of infected predators exceeds the recovery rate because `α = γ + α*` with a
positive disease mortality `α*`.

Source: Y. Gao, M. Banerjee and T. V. Ta, *Math. Comput. Simul.* 227 (2025), Section 2 (the
parameters are positive constants) and Introduction (`α = γ + α*`). -/
structure Hypotheses (P : Parameters) : Prop where
  /-- Prey growth is positive. -/
  a₁_pos : 0 < P.a₁
  /-- Prey self-limitation is positive. -/
  b₁_pos : 0 < P.b₁
  /-- The predation rate is positive. -/
  a_pos : 0 < P.a
  /-- The half-saturation constant is positive. -/
  b_pos : 0 < P.b
  /-- The capacity constant is positive. -/
  c_pos : 0 < P.c
  /-- The density dependence is positive. -/
  h_pos : 0 < P.h
  /-- Predator growth is positive. -/
  a₂_pos : 0 < P.a₂
  /-- The incidence numerator is positive. -/
  βstar_pos : 0 < P.βstar
  /-- The incidence saturation constant is positive. -/
  k_pos : 0 < P.k
  /-- The recovery rate is positive. -/
  γ_pos : 0 < P.γ
  /-- Infected predators are removed faster than they recover: `α = γ + α*` with `α* > 0`. -/
  γ_lt_α : P.γ < P.α
  /-- The noise intensities are positive. -/
  σ_pos : 0 < P.σ₁ ∧ 0 < P.σ₂ ∧ 0 < P.σ₃

namespace Hypotheses

variable {P : Parameters} (hP : Hypotheses P)
include hP

/-- **The incidence is bounded by `β*` on each class.** For nonnegative densities,
`β(S,I) S ≤ β*` and `β(S,I) I ≤ β*`: the bounds the source's logarithmic estimates use.

Source: Y. Gao, M. Banerjee and T. V. Ta, *Math. Comput. Simul.* 227 (2025), Section 2 (the
bounds on the standard incidence). -/
theorem incidence_mul_le_betaStar {S I : ℝ} (hS : 0 ≤ S) (hI : 0 ≤ I) :
    P.incidence S I * S ≤ P.βstar ∧ P.incidence S I * I ≤ P.βstar := by
  have hk := hP.k_pos
  have hβ := hP.βstar_pos
  have hden : 0 < S + I + P.k := by linarith
  constructor
  · rw [Parameters.incidence, div_mul_eq_mul_div, div_le_iff₀ hden]
    nlinarith
  · rw [Parameters.incidence, div_mul_eq_mul_div, div_le_iff₀ hden]
    nlinarith

/-- **The predator carrying capacity lies between `a₂ c / (1 + h c)` and `a₂ / h`.**

Source: Y. Gao, M. Banerjee and T. V. Ta, *Math. Comput. Simul.* 227 (2025), Section 2 (the
range of the predator carrying capacity). -/
theorem predatorCapacity_mem_Icc {x : ℝ} (hx : 0 ≤ x) :
    P.predatorCapacity x ∈ Icc (P.a₂ * P.c / (1 + P.h * P.c)) (P.a₂ / P.h) := by
  have hc := hP.c_pos
  have hh := hP.h_pos
  have ha₂ := hP.a₂_pos
  have hcx : 0 < P.c + x := by linarith
  have hinv : 0 < 1 / (P.c + x) + P.h := by positivity
  constructor
  · rw [Parameters.predatorCapacity, div_le_div_iff₀ (by positivity) hinv]
    have h1 : P.c * (1 / (P.c + x)) ≤ 1 := by
      rw [mul_one_div, div_le_one hcx]
      linarith
    nlinarith [h1, ha₂.le, mul_pos ha₂ hh]
  · rw [Parameters.predatorCapacity, div_le_div_iff₀ hinv hh]
    have : 0 < 1 / (P.c + x) := by positivity
    nlinarith

/-- **Infected predators are removed faster than they recover.** -/
theorem gamma_lt_alpha : P.γ < P.α := hP.γ_lt_α

end Hypotheses

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **An admissible triple of drivers**: three real Brownian motions with continuous paths,
adapted to the filtration, with increments independent of the past, and independent of one
another — the source's independent Brownian motions.

Source: Y. Gao, M. Banerjee and T. V. Ta, *Math. Comput. Simul.* 227 (2025), Section 2 (the
system is driven by independent Brownian motions). -/
structure IsDriverTriple (prob : Measure Ω) (F : Filtration ℝ≥0 mΩ)
    (W₁ W₂ W₃ : ℝ≥0 → Ω → ℝ) : Prop where
  /-- Each driver is a real Brownian motion. -/
  brownian : IsBrownianReal W₁ prob ∧ IsBrownianReal W₂ prob ∧ IsBrownianReal W₃ prob
  /-- Each driver has continuous paths. -/
  continuous_paths : (∀ ω, Continuous fun t ↦ W₁ t ω) ∧ (∀ ω, Continuous fun t ↦ W₂ t ω) ∧
    ∀ ω, Continuous fun t ↦ W₃ t ω
  /-- Each driver is adapted to the filtration. -/
  adapted : Adapted F W₁ ∧ Adapted F W₂ ∧ Adapted F W₃
  /-- Each increment is independent of the past. -/
  increments : ∀ s t : ℝ≥0, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω ↦ W₁ t ω - W₁ s ω) inferInstance) (F s) prob ∧
      Indep (MeasurableSpace.comap (fun ω ↦ W₂ t ω - W₂ s ω) inferInstance) (F s) prob ∧
      Indep (MeasurableSpace.comap (fun ω ↦ W₃ t ω - W₃ s ω) inferInstance) (F s) prob
  /-- The three drivers are independent of one another. -/
  independent : iIndepFun (fun i : Fin 3 => fun ω : Ω => fun t : ℝ≥0 =>
    (![W₁, W₂, W₃] i) t ω) prob

/-- **A strong solution of the stochastic system** on a filtered probability space: each
coordinate is a progressively measurable process with continuous paths whose diffusion
coefficient is Itô-approximable, and which equals its initial value plus the Lebesgue integral
of its drift plus the Itô integral of its diffusion coefficient, almost surely at every time.

Source: Y. Gao, M. Banerjee and T. V. Ta, *Math. Comput. Simul.* 227 (2025), Section 2, the
system; the strong-solution notion is the standard one, written with the repository's Itô
integral. -/
def IsSolution (P : Parameters) (prob : Measure Ω) (F : Filtration ℝ≥0 mΩ)
    (W₁ W₂ W₃ : ℝ≥0 → Ω → ℝ) (x S I : ℝ≥0 → Ω → ℝ) : Prop :=
  (IsProgressive F x ∧ IsProgressive F S ∧ IsProgressive F I) ∧
    (∀ᵐ ω ∂prob, Continuous fun t ↦ x t ω) ∧
    (∀ᵐ ω ∂prob, Continuous fun t ↦ S t ω) ∧
    (∀ᵐ ω ∂prob, Continuous fun t ↦ I t ω) ∧
    (∀ t, IsItoApproximable prob F (fun s ω ↦ P.σ₁ * x s ω) t) ∧
    (∀ t, IsItoApproximable prob F (fun s ω ↦ P.σ₂ * S s ω) t) ∧
    (∀ t, IsItoApproximable prob F (fun s ω ↦ P.σ₃ * I s ω) t) ∧
    (∀ t : ℝ≥0, ∀ᵐ ω ∂prob, x t ω = x 0 ω +
      (∫ u in (0 : ℝ)..(t : ℝ), P.preyDrift (x u.toNNReal ω) (S u.toNNReal ω) (I u.toNNReal ω)) +
        itoIntegral prob F W₁ (fun s ω ↦ P.σ₁ * x s ω) t ω) ∧
    (∀ t : ℝ≥0, ∀ᵐ ω ∂prob, S t ω = S 0 ω +
      (∫ u in (0 : ℝ)..(t : ℝ),
        P.susceptibleDrift (x u.toNNReal ω) (S u.toNNReal ω) (I u.toNNReal ω)) +
        itoIntegral prob F W₂ (fun s ω ↦ P.σ₂ * S s ω) t ω) ∧
    ∀ t : ℝ≥0, ∀ᵐ ω ∂prob, I t ω = I 0 ω +
      (∫ u in (0 : ℝ)..(t : ℝ), P.infectedDrift (S u.toNNReal ω) (I u.toNNReal ω)) +
        itoIntegral prob F W₃ (fun s ω ↦ P.σ₃ * I s ω) t ω

/-- **A solution staying in the closed positive octant.**

Source: Y. Gao, M. Banerjee and T. V. Ta, *Math. Comput. Simul.* 227 (2025), Section 2,
Theorem 2.1. -/
def IsNonnegativeSolution (P : Parameters) (prob : Measure Ω) (F : Filtration ℝ≥0 mΩ)
    (W₁ W₂ W₃ : ℝ≥0 → Ω → ℝ) (x S I : ℝ≥0 → Ω → ℝ) : Prop :=
  IsSolution P prob F W₁ W₂ W₃ x S I ∧
    ∀ᵐ ω ∂prob, ∀ t : ℝ≥0, 0 ≤ x t ω ∧ 0 ≤ S t ω ∧ 0 ≤ I t ω

/-- **A solution staying in the open positive octant.**

Source: Y. Gao, M. Banerjee and T. V. Ta, *Math. Comput. Simul.* 227 (2025), Section 2,
Theorem 2.1. -/
def IsPositiveSolution (P : Parameters) (prob : Measure Ω) (F : Filtration ℝ≥0 mΩ)
    (W₁ W₂ W₃ : ℝ≥0 → Ω → ℝ) (x S I : ℝ≥0 → Ω → ℝ) : Prop :=
  IsSolution P prob F W₁ W₂ W₃ x S I ∧
    ∀ᵐ ω ∂prob, ∀ t : ℝ≥0, 0 < x t ω ∧ 0 < S t ω ∧ 0 < I t ω

end Domains.Biology.Ecology.StochasticPredatorPreyDisease
