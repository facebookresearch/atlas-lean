/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.DiscreteDelay
public import MathlibExt.Analysis.ODE.LinearizedSpectralStability
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# Two-strain competition with delayed cross-immunity

In order, the four populations are susceptibles `S`, infectives `I₁` and `I₂` of the established
and emerging strains, and individuals `Rₗ` who have recovered from strain 1 and can now acquire
strain 2. Only the inflow to `Rₗ` reads the past. The delay `τ` is separate from the rates so
that one can compare the characteristic functions at different delays for the same state.

## References

The model follows the ATLAS article *Equilibria and harmless delay in the two-strain
cross-immunity model*, Model and Reproduction numbers and equilibria. Its reference is
[B. Pell, S. Brozak, T. Phan, F. Wu and Y. Kuang, *The emergence of a virus variant: dynamics
of a competition model with cross-immunity time-delay validated by wastewater surveillance data
for COVID-19* (J. Math. Biol. 86 (2023), 63, §2, system (1) and (3)–(7))][pell2023emergence]
(not read; unverified).
-/

@[expose] public section

open Set
open MathlibExt.Analysis.ODE.DiscreteDelay (IsDelaySolution)
open WantedExt.Biology.WilsonCowanStabilityWanted (jacobian)

namespace Domains.Biology.Epidemiology.DelayedCrossImmunity

/-- Rates of the two-strain model, excluding the duration of cross-immunity. -/
structure Params where
  /-- Susceptible recruitment. -/
  a : ℝ
  /-- Natural mortality. -/
  d : ℝ
  /-- Mortality while infected with strain 1. -/
  d₁ : ℝ
  /-- Mortality while infected with strain 2. -/
  d₂ : ℝ
  /-- Recovery from strain 1. -/
  γ₁ : ℝ
  /-- Recovery from strain 2. -/
  γ₂ : ℝ
  /-- Transmission of strain 1. -/
  β₁ : ℝ
  /-- Transmission of strain 2. -/
  β₂ : ℝ

/-- Initial populations for delay `τ ≥ 0`: the four coordinates are continuous, bounded and
nonnegative on `[-τ, 0]`. Nothing is required outside this interval. -/
def IsHistory (τ : ℝ) (φ : ℝ → Fin 4 → ℝ) : Prop :=
  ContinuousOn φ (Icc (-τ) 0) ∧ Bornology.IsBounded (φ '' Icc (-τ) 0) ∧
    ∀ s ∈ Icc (-τ) 0, 0 ≤ φ s

namespace Params

variable (p : Params)

/-- Recruitment, mortality, recovery and transmission rates are all strictly positive. -/
def Admissible : Prop :=
  0 < p.a ∧ 0 < p.d ∧ 0 < p.d₁ ∧ 0 < p.d₂ ∧ 0 < p.γ₁ ∧ 0 < p.γ₂ ∧ 0 < p.β₁ ∧ 0 < p.β₂

/-- Rates of change for the current state `x = (S, I₁, I₂, Rₗ)`, with `y` the state one delay
earlier. Only the inflow from past infections depends on `y`:
`S' = a - d S - β₁ S I₁ - β₂ S I₂`, `I₁' = β₁ S I₁ - (γ₁ + d₁) I₁`,
`I₂' = β₂ S I₂ + β₂ Rₗ I₂ - (γ₂ + d₂) I₂`, `Rₗ' = γ₁ y₁ - β₂ Rₗ I₂ - d Rₗ`.

Source: ATLAS, *Equilibria and harmless delay in the two-strain cross-immunity model*, Model,
citing [B. Pell, S. Brozak, T. Phan, F. Wu and Y. Kuang, *The emergence of a virus variant:
dynamics of a competition model with cross-immunity time-delay validated by wastewater
surveillance data for COVID-19* (§2, system (1))][pell2023emergence] (not read; unverified). -/
noncomputable def field (x y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![p.a - p.d * x 0 - p.β₁ * x 0 * x 1 - p.β₂ * x 0 * x 2,
    p.β₁ * x 0 * x 1 - (p.γ₁ + p.d₁) * x 1,
    p.β₂ * x 0 * x 2 + p.β₂ * x 3 * x 2 - (p.γ₂ + p.d₂) * x 2,
    p.γ₁ * y 1 - p.β₂ * x 3 * x 2 - p.d * x 3]

/-- A solution agrees with `φ` on `[-τ, 0]`, is continuous on `[-τ, ∞)` and has right derivative
`field (x t) (x (t - τ))` at each `t ≥ 0`. Neither nonnegativity nor boundedness at positive
times is built into this condition. -/
def IsSolution (τ : ℝ) (φ x : ℝ → Fin 4 → ℝ) : Prop :=
  IsDelaySolution (fun _ u v => p.field u (v ())) (fun _ : Unit => τ) τ φ x

/-- Paths for the delay stability predicates, which measure closeness at *all* nonpositive
times. Extending the initial history constantly before `-τ` makes that test exactly closeness
on `[-τ, 0]`, including the singleton interval for `τ = 0`. -/
def IsTrajectory (τ : ℝ) (x : ℝ → Fin 4 → ℝ) : Prop :=
  (∃ φ, IsHistory τ φ ∧ p.IsSolution τ φ x) ∧ ∀ t < -τ, x t = x (-τ)

/-- Every solution from an admissible history gives a stability-test path by changing only
values before the history begins. -/
theorem IsSolution.isTrajectory {p : Params} {τ : ℝ} {φ x : ℝ → Fin 4 → ℝ}
    (hx : p.IsSolution τ φ x) (hτ : 0 ≤ τ) (hφ : IsHistory τ φ) :
    p.IsTrajectory τ (fun t => x (max t (-τ))) := by
  refine ⟨⟨φ, hφ, ?_⟩, fun t ht => by simp only [max_eq_right ht.le, max_self]⟩
  have heq : EqOn (fun t => x (max t (-τ))) x (Ici (-τ)) :=
    fun t ht => congrArg x (max_eq_left ht)
  refine ⟨fun t ht => (heq ht.1).trans (hx.eqOn_history ht), hx.continuousOn.congr heq, ?_⟩
  intro t ht
  have h : -τ ≤ t := (neg_nonpos.mpr hτ).trans ht
  change HasDerivWithinAt _ (p.field (x (max t (-τ))) (x (max (t - τ) (-τ)))) _ _
  rw [max_eq_left h, max_eq_left (show -τ ≤ t - τ by simpa using sub_le_sub ht (le_refl τ))]
  exact (hx.hasDerivWithinAt t ht).congr (fun _ hs => heq (h.trans hs)) (heq h)

/-- A nonnegative steady state: the delayed and current states coincide and every rate vanishes. -/
def IsEquilibrium (e : Fin 4 → ℝ) : Prop := 0 ≤ e ∧ p.field e e = 0

/-- Strain 1 reproduction number `a β₁ / (d (d₁ + γ₁))` (division by zero gives zero). -/
noncomputable def R₁ : ℝ := p.a * p.β₁ / (p.d * (p.d₁ + p.γ₁))

/-- Strain 2 reproduction number `a β₂ / (d (d₂ + γ₂))` (division by zero gives zero). -/
noncomputable def R₂ : ℝ := p.a * p.β₂ / (p.d * (p.d₂ + p.γ₂))

/-- The threshold `f(R₁) = a β₁ / (d (γ₁ R₁ + d₁))` for invasion by strain 2, evaluated at the
model's own `R₁` (division by zero gives zero). -/
noncomputable def invasionThreshold : ℝ := p.a * p.β₁ / (p.d * (p.γ₁ * p.R₁ + p.d₁))

/-- Disease-free state `(a/d, 0, 0, 0)` (division by zero gives zero). -/
noncomputable def E₀ : Fin 4 → ℝ := ![p.a / p.d, 0, 0, 0]

/-- Strain-1-only candidate with susceptible level `(γ₁ + d₁)/β₁`, infectious level
`d (R₁ - 1)/β₁` and recovered level `γ₁ (R₁ - 1)/β₁`. For positive rates the infectious level
is positive only above `R₁ = 1`. Division by zero gives zero. -/
noncomputable def E₁ : Fin 4 → ℝ :=
  ![(p.γ₁ + p.d₁) / p.β₁, p.d / p.β₁ * (p.R₁ - 1), 0, p.γ₁ / p.β₁ * (p.R₁ - 1)]

/-- Strain-2-only candidate with susceptible level `(γ₂ + d₂)/β₂`, infectious level
`d (R₂ - 1)/β₂` and no recovered individuals from strain 1. For positive rates the infectious
level is positive only above `R₂ = 1`. Division by zero gives zero. -/
noncomputable def E₂ : Fin 4 → ℝ :=
  ![(p.γ₂ + p.d₂) / p.β₂, 0, p.d / p.β₂ * (p.R₂ - 1), 0]

/-- The characteristic determinant at `e` for a mode with exponent `z`. The current and delayed
Jacobians `A, B` are the partial derivatives of `field` at `(e, e)`; only `B` carries the
factor `exp(-z τ)` in `det (z 𝟙 - (A + exp(-z τ) B))`. -/
noncomputable def charFun (τ : ℝ) (e : Fin 4 → ℝ) (z : ℂ) : ℂ :=
  let A := (jacobian (fun x => p.field x e) e).map Complex.ofReal
  let B := (jacobian (p.field e) e).map Complex.ofReal
  (z • (1 : Matrix (Fin 4) (Fin 4) ℂ) - (A + Complex.exp (-(z * τ)) • B)).det

end Params

end Domains.Biology.Epidemiology.DelayedCrossImmunity
