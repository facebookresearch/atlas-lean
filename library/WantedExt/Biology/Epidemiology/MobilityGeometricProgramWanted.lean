/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Optimal mobility restrictions as geometric programs

A discrete-time epidemic model with exposed `E`, symptomatic `I`, asymptomatic `A`, hospitalized
`H`, recovered `R` and dead `D` compartments and a fixed susceptible level `S₀`, whose infection
rate is a posynomial `β(t) = f(u(t))` of positive mobility controls `u(t) ∈ ℝᴷ`. The statement
below records that hospitalizations and deaths are posynomials in the controls, that minimizing
discounted deaths under an economic budget and a hospital capacity is a geometric program, that
minimizing the economic cost within the hospital capacity is another, and that if this cost
program has a positive minimizer, its value is the least feasible budget.

Source: M. Hayhoe, F. Barreras and V. M. Preciado, *Data-Driven Control of the COVID-19 Outbreak
via Non-Pharmaceutical Interventions: A Geometric Programming Approach*, arXiv:2011.01392 (2020),
Section 2 (posynomials and geometric programs), Section 3 (model), Section 5 (Lemma 5.1 and
Theorems 5.2 and 5.3) and Appendix A; published as *Multitask learning and nonlinear optimal
control of the COVID-19 outbreak: A geometric programming approach*, Annual Reviews in Control 52
(2021), 495–507, https://doi.org/10.1016/j.arcontrol.2021.04.014.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.MobilityGeometricProgramWanted

open Finset

section Posynomials

variable {ι : Type*} [Fintype ι]

/-- A monomial in positive variables `x : ι → ℝ`: on the positive orthant,
`f x = c * ∏ j, x j ^ a j` for a coefficient `c > 0` and real exponents `a j`. -/
def IsMonomial (f : (ι → ℝ) → ℝ) : Prop :=
  ∃ (c : ℝ) (a : ι → ℝ), 0 < c ∧ ∀ x : ι → ℝ, (∀ j, 0 < x j) → f x = c * ∏ j, x j ^ a j

/-- A posynomial in positive variables `x : ι → ℝ`: on the positive orthant, `f` is a finite sum
`∑ k, c k * ∏ j, x j ^ a k j` of monomials, with coefficients `c k > 0` and real exponents
`a k j`. The empty sum counts, so the zero function is a posynomial. -/
def IsPosynomial (f : (ι → ℝ) → ℝ) : Prop :=
  ∃ (n : ℕ) (c : Fin n → ℝ) (a : Fin n → ι → ℝ), (∀ k, 0 < c k) ∧
    ∀ x : ι → ℝ, (∀ j, 0 < x j) → f x = ∑ k, c k * ∏ j, x j ^ a k j

/-- On the positive orthant, `S` is cut out by finitely many posynomial inequalities
`q i x ≤ 1` and monomial equalities `h k x = 1`, the constraints of a geometric program. -/
def IsGeometricConstraintSet (S : Set (ι → ℝ)) : Prop :=
  ∃ (m p : ℕ) (q : Fin m → (ι → ℝ) → ℝ) (h : Fin p → (ι → ℝ) → ℝ),
    (∀ i, IsPosynomial (q i)) ∧ (∀ k, IsMonomial (h k)) ∧
    ∀ x : ι → ℝ, (∀ j, 0 < x j) → (x ∈ S ↔ (∀ i, q i x ≤ 1) ∧ ∀ k, h k x = 1)

/-- Minimizing `f x` over the positive `x ∈ S` is a geometric program: `f` is a posynomial and,
on the positive orthant, `S` is cut out by posynomial inequalities `q i x ≤ 1` and monomial
equalities `h k x = 1`. -/
def IsGeometricProgram (f : (ι → ℝ) → ℝ) (S : Set (ι → ℝ)) : Prop :=
  IsPosynomial f ∧ IsGeometricConstraintSet S

end Posynomials

/-- The parameters of the model: transition probabilities `ρEI`, `ρEA`, `ρIR`, `ρIH`, `ρAR`,
`ρHR` and `ρHD`, the nonnegative weight `αD` of the hospital outflow `ρHR H` that enters `D` (a
proportion when `αD ≤ 1`), the weight `γA` of asymptomatic infectiousness and the fixed
susceptible level `S₀`. -/
structure Params where
  /-- Transition probability `ρEI` from exposed to symptomatic. -/
  ρEI : ℝ
  /-- Transition probability `ρEA` from exposed to asymptomatic. -/
  ρEA : ℝ
  /-- Transition probability `ρIR` from symptomatic to recovered. -/
  ρIR : ℝ
  /-- Transition probability `ρIH` from symptomatic to hospitalized. -/
  ρIH : ℝ
  /-- Transition probability `ρAR` from asymptomatic to recovered. -/
  ρAR : ℝ
  /-- Transition probability `ρHR` of the hospital outflow split between recovered and dead. -/
  ρHR : ℝ
  /-- Transition probability `ρHD`, which enters only the diagonal coefficient `1 - ρHR - ρHD` of
  `H` (the fraction that stays hospitalized); unlike `ρHR H`, the outflow `ρHD H` enters no
  compartment. -/
  ρHD : ℝ
  /-- Nonnegative weight `αD` of the hospital outflow `ρHR H` that enters `D`, a proportion when
  `αD ≤ 1`; the difference `(1 - αD) ρHR H` enters `R`. -/
  αD : ℝ
  /-- Weight `γA` of the infectiousness of asymptomatic individuals. -/
  γA : ℝ
  /-- Fixed susceptible level `S₀`. -/
  S₀ : ℝ

namespace Params

/-- Parameter restrictions: the transition probabilities are nonnegative and so are the
diagonal coefficients `1 - ρEI - ρEA`, `1 - ρIR - ρIH`, `1 - ρAR` and `1 - ρHR - ρHD`; the death
weight `αD`, the weight `γA` and the susceptible level `S₀` are nonnegative. -/
structure IsValid (p : Params) : Prop where
  ρEI_nonneg : 0 ≤ p.ρEI
  ρEA_nonneg : 0 ≤ p.ρEA
  ρIR_nonneg : 0 ≤ p.ρIR
  ρIH_nonneg : 0 ≤ p.ρIH
  ρAR_nonneg : 0 ≤ p.ρAR
  ρHR_nonneg : 0 ≤ p.ρHR
  ρHD_nonneg : 0 ≤ p.ρHD
  diagE_nonneg : 0 ≤ 1 - p.ρEI - p.ρEA
  diagI_nonneg : 0 ≤ 1 - p.ρIR - p.ρIH
  diagA_nonneg : 0 ≤ 1 - p.ρAR
  diagH_nonneg : 0 ≤ 1 - p.ρHR - p.ρHD
  αD_nonneg : 0 ≤ p.αD
  γA_nonneg : 0 ≤ p.γA
  S₀_nonneg : 0 ≤ p.S₀

end Params

/-- The compartments of the model at one time. -/
structure State where
  /-- Exposed individuals `E`. -/
  E : ℝ
  /-- Symptomatic infected individuals `I`. -/
  I : ℝ
  /-- Asymptomatic infected individuals `A`. -/
  A : ℝ
  /-- Hospitalized individuals `H`. -/
  H : ℝ
  /-- Recovered individuals `R`. -/
  R : ℝ
  /-- Dead individuals `D`. -/
  D : ℝ

/-- Every compartment is nonnegative. -/
structure State.IsNonneg (s : State) : Prop where
  E_nonneg : 0 ≤ s.E
  I_nonneg : 0 ≤ s.I
  A_nonneg : 0 ≤ s.A
  H_nonneg : 0 ≤ s.H
  R_nonneg : 0 ≤ s.R
  D_nonneg : 0 ≤ s.D

/-- One step of the dynamics at infection rate `β`:
`E' = (1 - ρEI - ρEA) E + S₀ β (γA A + I)`, `I' = (1 - ρIR - ρIH) I + ρEI E`,
`A' = (1 - ρAR) A + ρEA E`, `H' = (1 - ρHR - ρHD) H + ρIH I`,
`R' = R + ρIR I + ρAR A + (1 - αD) ρHR H` and `D' = D + αD ρHR H`. -/
def step (p : Params) (β : ℝ) (s : State) : State where
  E := (1 - p.ρEI - p.ρEA) * s.E + p.S₀ * β * (p.γA * s.A + s.I)
  I := (1 - p.ρIR - p.ρIH) * s.I + p.ρEI * s.E
  A := (1 - p.ρAR) * s.A + p.ρEA * s.E
  H := (1 - p.ρHR - p.ρHD) * s.H + p.ρIH * s.I
  R := s.R + p.ρIR * s.I + p.ρAR * s.A + (1 - p.αD) * p.ρHR * s.H
  D := s.D + p.αD * p.ρHR * s.H

/-- The trajectory from the initial state `s₀` under the infection rates `β 0, β 1, …`. -/
def trajectory (p : Params) (β : ℕ → ℝ) (s₀ : State) : ℕ → State
  | 0 => s₀
  | t + 1 => step p (β t) (trajectory p β s₀ t)

variable {T K : ℕ}

/-- The mobility control `u(t) = (x (t, k))ₖ` at time `t < T` of a strategy `x`, whose entries
are the decision variables. -/
def control (x : Fin T × Fin K → ℝ) (t : Fin T) : Fin K → ℝ :=
  fun k => x (t, k)

/-- The infection rate `β(t) = f(u(t))` at times `t < T`, and `0` from the horizon `T` on; no
state up to time `T` depends on the latter. -/
def infectionRate (f : (Fin K → ℝ) → ℝ) (x : Fin T × Fin K → ℝ) (t : ℕ) : ℝ :=
  if h : t < T then f (control x ⟨t, h⟩) else 0

/-- The state at time `t` under the strategy `x`, from the initial state `s₀`. -/
def stateAt (p : Params) (s₀ : State) (f : (Fin K → ℝ) → ℝ)
    (x : Fin T × Fin K → ℝ) (t : ℕ) : State :=
  trajectory p (infectionRate f x) s₀ t

/-- The total economic cost `∑_{t=0}^{T-1} C_t(u(t))` of the strategy `x`. -/
def totalCost (C : Fin T → (Fin K → ℝ) → ℝ) (x : Fin T × Fin K → ℝ) : ℝ :=
  ∑ t, C t (control x t)

/-- The discounted deaths `J = ∑_{t=1}^{T-1} γD^t D(t) + γ∞ D(T)` of the strategy `x`, with
terminal weight `γ∞ = γD^T / (1 - γD)`. -/
noncomputable def discountedDeaths (p : Params) (s₀ : State) (f : (Fin K → ℝ) → ℝ) (γD : ℝ)
    (x : Fin T × Fin K → ℝ) : ℝ :=
  ∑ t ∈ Ico 1 T, γD ^ t * (stateAt p s₀ f x t).D + γD ^ T / (1 - γD) * (stateAt p s₀ f x T).D

/-- The strategies whose hospitalizations satisfy `H(t) ≤ τH` for `t = 1, …, T` and whose
controls `u(0), …, u(T-1)` all lie in the admissible set `U`. -/
def withinCapacity (p : Params) (s₀ : State) (f : (Fin K → ℝ) → ℝ) (U : Set (Fin K → ℝ))
    (τH : ℝ) : Set (Fin T × Fin K → ℝ) :=
  {x | (∀ t ∈ Icc 1 T, (stateAt p s₀ f x t).H ≤ τH) ∧ ∀ t, control x t ∈ U}

/-- The strategies of `withinCapacity p s₀ f U τH` whose total cost is at most the budget `Γ`. -/
def withinBudget (p : Params) (s₀ : State) (f : (Fin K → ℝ) → ℝ) (C : Fin T → (Fin K → ℝ) → ℝ)
    (U : Set (Fin K → ℝ)) (τH Γ : ℝ) : Set (Fin T × Fin K → ℝ) :=
  {x | totalCost C x ≤ Γ ∧ x ∈ withinCapacity p s₀ f U τH}

/-- **Optimal mobility restrictions as geometric programs** (Hayhoe, Barreras and Preciado).
Consider the model `step` with valid parameters (nonnegative transition probabilities and
diagonal coefficients `1 - ρEI - ρEA`, `1 - ρIR - ρIH`, `1 - ρAR`, `1 - ρHR - ρHD`, and
nonnegative `αD`, `γA` and `S₀`), a nonnegative initial state, a horizon `T` and `K` mobility
categories; the population size `N` of the source does not enter the dynamics. A strategy
`x : Fin T × Fin K → ℝ` with positive entries gives the controls `u(t) = (x (t, k))ₖ` for
`t = 0, …, T - 1`, and the infection rate is `β(t) = f(u(t))` for a posynomial `f`. Let the cost
functions `C t` be posynomials, let the admissible set `U` be cut out on the positive orthant by
posynomial inequalities and monomial equalities, let `γD ∈ (0, 1)` and let `τH` be a hospital
capacity. Here a posynomial is a sum of monomials `c ∏ⱼ xⱼ ^ aⱼ` with `c > 0` and real exponents,
the empty sum included: the source's definition takes one or more monomials, but zero initial
compartments make `H(t)` vanish identically for small `t`. Only positive variables are considered.
Then:

1. for every `t ≤ T`, the hospitalizations `H(t)` and the deaths `D(t)` are posynomials in the
   entries of `x`;
2. for every budget `Γ`, minimizing the discounted deaths
   `J = ∑_{t=1}^{T-1} γD^t D(t) + γ∞ D(T)`, `γ∞ = γD^T / (1 - γD)`, subject to
   `∑_{t=0}^{T-1} C_t(u(t)) ≤ Γ`, `H(t) ≤ τH` for `t = 1, …, T` and `u(t) ∈ U` for
   `t = 0, …, T - 1` is a geometric program (`IsGeometricProgram`), so its optimal strategies are
   the solutions of a geometric program;
3. minimizing the total cost `∑_{t=0}^{T-1} C_t(u(t))` subject to `H(t) ≤ τH` for `t = 1, …, T`
   and `u(t) ∈ U` is a geometric program;
4. for every positive minimizer `u⋆` of that program, `Γ⋆ = ∑_{t=0}^{T-1} C_t(u⋆(t))` is the
   least budget `Γ` for which the program of item 2 has a feasible positive strategy, and every
   budget `Γ ≥ Γ⋆` gives it one.

Source: Hayhoe, Barreras and Preciado, arXiv:2011.01392 (2020), Section 3 (equations (3.1)–(3.6)),
Lemma 5.1, Theorems 5.2 and 5.3 and Appendix A; geometric programs as in its Section 2. -/
theorem_wanted optimal_mobility_restrictions_are_geometric_programs
    (p : Params) (hp : p.IsValid) (s₀ : State) (hs₀ : s₀.IsNonneg)
    (f : (Fin K → ℝ) → ℝ) (hf : IsPosynomial f)
    (C : Fin T → (Fin K → ℝ) → ℝ) (hC : ∀ t, IsPosynomial (C t))
    (U : Set (Fin K → ℝ)) (hU : IsGeometricConstraintSet U)
    (γD : ℝ) (hγD : γD ∈ Set.Ioo 0 1) (τH : ℝ) :
    (∀ t ≤ T, IsPosynomial (fun x : Fin T × Fin K → ℝ => (stateAt p s₀ f x t).H) ∧
        IsPosynomial (fun x : Fin T × Fin K → ℝ => (stateAt p s₀ f x t).D)) ∧
      (∀ Γ : ℝ, IsGeometricProgram (discountedDeaths p s₀ f γD)
        (withinBudget p s₀ f C U τH Γ)) ∧
      IsGeometricProgram (totalCost C) (withinCapacity p s₀ f U τH) ∧
      ∀ uStar : Fin T × Fin K → ℝ, (∀ j, 0 < uStar j) →
        uStar ∈ withinCapacity p s₀ f U τH →
        (∀ x : Fin T × Fin K → ℝ, (∀ j, 0 < x j) → x ∈ withinCapacity p s₀ f U τH →
          totalCost C uStar ≤ totalCost C x) →
        IsLeast {Γ : ℝ | ∃ x : Fin T × Fin K → ℝ, (∀ j, 0 < x j) ∧
            x ∈ withinBudget p s₀ f C U τH Γ} (totalCost C uStar) ∧
          ∀ Γ : ℝ, totalCost C uStar ≤ Γ →
            ∃ x : Fin T × Fin K → ℝ, (∀ j, 0 < x j) ∧ x ∈ withinBudget p s₀ f C U τH Γ

end WantedExt.Biology.Epidemiology.MobilityGeometricProgramWanted
