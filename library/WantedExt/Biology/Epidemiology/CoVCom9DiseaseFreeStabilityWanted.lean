/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Reproduction number and global stability of the CoVCom9 disease-free state

The state order is `S, E, I, Q, P, H, C, F, R`, and the infected matrix order is
`E, I, Q, P, H, C, F`. Standard incidence and the recovery and exit rates follow
Acheampong et al. (2021), equations (2.3) and (3.13). In particular, hospital
recovery is `κ₁H`, home-isolation recovery is `δ₁F`, and waning immunity is `τR`.
The hospital inflow uses `δ₂F`, as in (2.3h), (3.11) and (3.14), rather than the
`δ₂Q` printed in (2.3f). The next-generation formula is equation (3.15).

The source's nonnegative rates and six transmission probabilities in `[0, 1]`
are recorded in `Admissible`. Positive recruitment `Λ` and natural death `μ`
ensure a finite positive disease-free population `Λ/μ`; zero contact rate `φ`
is allowed. Every solution clause requires the source's `N(0) > 0`.
`Omega` retains the bounded nonnegative region, while `OmegaPositive` excludes
its zero-population boundary. No compactness of `OmegaPositive` is asserted.
Incidence is interpreted only at positive total population; positivity along
forward curves is included in the statement, and finite escaping segments
are explicitly required to stay in `OmegaPositive`.

Population boundedness is expressed by an eventual upper bound for every
positive error, avoiding an unqualified real-valued limsup. Stability and
attraction are conditional on forward integral curves; solution existence is
not supplied by these clauses. The superthreshold conclusion asserts feasible
finite-segment escape. No threshold conclusion is stated at `R₀ = 1`.

Sources: E. Acheampong et al., "Modelling COVID-19 Transmission Dynamics in
Ghana", arXiv:2102.02984 (2021), Section 2, Lemmas 1–2, Section 3 and Theorem 1,
https://doi.org/10.48550/arXiv.2102.02984; published version, "Mathematical
modelling of earlier stages of COVID-19 transmission dynamics in Ghana",
Results in Physics 34 (2022), 105193, https://doi.org/10.1016/j.rinp.2022.105193.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

namespace WantedExt.Biology.Epidemiology.CoVCom9DiseaseFreeStabilityWanted

open Filter Topology

/-- **Parameters of the CoVCom9 model**, with no sign assumptions: recruitment `Λ`, natural death
`μ`, contact rate `φ`, relative infectiousness `α₁, α₂, α₃` of `E, Q, P` and `β₁, β₂, β₃` of
`H, C, F`, transfer rates `ε₁` (E to I), `ε₂` (E to Q), `γ₁` (I to P), `γ₂` (I to R), `υ₁` (Q to P),
`υ₂` (Q to S), `ρ₁, ρ₂, ρ₃` (P to H, C, F), `η` (C to H), `κ₁` (H to R), `κ₂` (H to C), `κ₃` (H to
F), `δ₁` (F to R), `δ₂` (F to H), disease-induced death rates `d₁, …, d₇` of `E, I, Q, P, H, C, F`,
and waning rate `τ` (R to S). -/
structure Params where
  /-- Recruitment rate `Λ` of susceptibles. -/
  Λ : ℝ
  /-- Natural death rate `μ`. -/
  μ : ℝ
  /-- Effective contact rate `φ`. -/
  φ : ℝ
  /-- Relative infectiousness `α₁` of exposed individuals. -/
  α₁ : ℝ
  /-- Relative infectiousness `α₂` of quarantined suspects. -/
  α₂ : ℝ
  /-- Relative infectiousness `α₃` of test-positive individuals. -/
  α₃ : ℝ
  /-- Relative infectiousness `β₁` of hospitalized individuals. -/
  β₁ : ℝ
  /-- Relative infectiousness `β₂` of critical-care individuals. -/
  β₂ : ℝ
  /-- Relative infectiousness `β₃` of self-isolated individuals. -/
  β₃ : ℝ
  /-- Progression rate `ε₁` from exposed to symptomatic infectious. -/
  ε₁ : ℝ
  /-- Quarantine rate `ε₂` of exposed individuals. -/
  ε₂ : ℝ
  /-- Testing rate `γ₁` of symptomatic infectives. -/
  γ₁ : ℝ
  /-- Recovery rate `γ₂` of symptomatic infectives. -/
  γ₂ : ℝ
  /-- Testing rate `υ₁` of quarantined suspects. -/
  υ₁ : ℝ
  /-- Release rate `υ₂` of quarantined suspects back to susceptible. -/
  υ₂ : ℝ
  /-- Hospitalization rate `ρ₁` of test-positive individuals. -/
  ρ₁ : ℝ
  /-- Critical-care admission rate `ρ₂` of test-positive individuals. -/
  ρ₂ : ℝ
  /-- Home-isolation rate `ρ₃` of test-positive individuals. -/
  ρ₃ : ℝ
  /-- Step-down rate `η` from critical care back to hospital. -/
  η : ℝ
  /-- Recovery rate `κ₁` of hospitalized individuals. -/
  κ₁ : ℝ
  /-- Escalation rate `κ₂` from hospital to critical care. -/
  κ₂ : ℝ
  /-- Discharge rate `κ₃` from hospital to home isolation. -/
  κ₃ : ℝ
  /-- Recovery rate `δ₁` of self-isolated individuals. -/
  δ₁ : ℝ
  /-- Readmission rate `δ₂` from home isolation to hospital. -/
  δ₂ : ℝ
  /-- Disease-induced death rate `d₁` of exposed individuals. -/
  d₁ : ℝ
  /-- Disease-induced death rate `d₂` of symptomatic infectives. -/
  d₂ : ℝ
  /-- Disease-induced death rate `d₃` of quarantined suspects. -/
  d₃ : ℝ
  /-- Disease-induced death rate `d₄` of test-positive individuals. -/
  d₄ : ℝ
  /-- Disease-induced death rate `d₅` of hospitalized individuals. -/
  d₅ : ℝ
  /-- Disease-induced death rate `d₆` of critical-care individuals. -/
  d₆ : ℝ
  /-- Disease-induced death rate `d₇` of self-isolated individuals. -/
  d₇ : ℝ
  /-- Waning rate `τ` at which recovered individuals lose immunity. -/
  τ : ℝ

namespace Params

/-- Source parameter restrictions: transfer, death, waning and contact rates
are nonnegative, and all six transmission probabilities lie in `[0, 1]`.
Positive recruitment and natural death are recorded separately to ensure
that the disease-free population `Λ/μ` is positive and well-defined. -/
structure Admissible (P : Params) : Prop where
  recruit_pos : 0 < P.Λ
  death_pos : 0 < P.μ
  contact_nonneg : 0 ≤ P.φ
  wE_nonneg : 0 ≤ P.α₁
  wE_le_one : P.α₁ ≤ 1
  wQ_nonneg : 0 ≤ P.α₂
  wQ_le_one : P.α₂ ≤ 1
  wP_nonneg : 0 ≤ P.α₃
  wP_le_one : P.α₃ ≤ 1
  wH_nonneg : 0 ≤ P.β₁
  wH_le_one : P.β₁ ≤ 1
  wC_nonneg : 0 ≤ P.β₂
  wC_le_one : P.β₂ ≤ 1
  wF_nonneg : 0 ≤ P.β₃
  wF_le_one : P.β₃ ≤ 1
  progI_nonneg : 0 ≤ P.ε₁
  progQ_nonneg : 0 ≤ P.ε₂
  testI_nonneg : 0 ≤ P.γ₁
  recI_nonneg : 0 ≤ P.γ₂
  testQ_nonneg : 0 ≤ P.υ₁
  relQ_nonneg : 0 ≤ P.υ₂
  hosp_nonneg : 0 ≤ P.ρ₁
  crit_nonneg : 0 ≤ P.ρ₂
  home_nonneg : 0 ≤ P.ρ₃
  stepDown_nonneg : 0 ≤ P.η
  recH_nonneg : 0 ≤ P.κ₁
  esc_nonneg : 0 ≤ P.κ₂
  disch_nonneg : 0 ≤ P.κ₃
  recF_nonneg : 0 ≤ P.δ₁
  readm_nonneg : 0 ≤ P.δ₂
  dE_nonneg : 0 ≤ P.d₁
  dI_nonneg : 0 ≤ P.d₂
  dQ_nonneg : 0 ≤ P.d₃
  dP_nonneg : 0 ≤ P.d₄
  dH_nonneg : 0 ≤ P.d₅
  dC_nonneg : 0 ≤ P.d₆
  dF_nonneg : 0 ≤ P.d₇
  waning_nonneg : 0 ≤ P.τ

/-- Total exit rate `π_E = ε₁ + ε₂ + μ + d₁` from the exposed compartment. -/
def piE (P : Params) : ℝ := P.ε₁ + P.ε₂ + P.μ + P.d₁

/-- Total exit rate `π_I = γ₁ + γ₂ + μ + d₂` from the symptomatic compartment. -/
def piI (P : Params) : ℝ := P.γ₁ + P.γ₂ + P.μ + P.d₂

/-- Total exit rate `π_Q = υ₁ + υ₂ + μ + d₃` from the quarantined compartment. -/
def piQ (P : Params) : ℝ := P.υ₁ + P.υ₂ + P.μ + P.d₃

/-- Total exit rate `π_P = ρ₁ + ρ₂ + ρ₃ + μ + d₄` from the test-positive
compartment. -/
def piP (P : Params) : ℝ := P.ρ₁ + P.ρ₂ + P.ρ₃ + P.μ + P.d₄

/-- Total exit rate `π_H = κ₁ + κ₂ + κ₃ + μ + d₅` from the hospital compartment. -/
def piH (P : Params) : ℝ := P.κ₁ + P.κ₂ + P.κ₃ + P.μ + P.d₅

/-- Total exit rate `π_C = η + μ + d₆` from the critical-care compartment. -/
def piC (P : Params) : ℝ := P.η + P.μ + P.d₆

/-- Total exit rate `π_F = δ₁ + δ₂ + μ + d₇` from the home-isolation compartment. -/
def piF (P : Params) : ℝ := P.δ₁ + P.δ₂ + P.μ + P.d₇

/-- Standard incidence
`f = φ (α₁E + I + α₂Q + α₃P + β₁H + β₂C + β₃F) S / N`.
Its epidemiological domain has `N > 0`, as required in the solution clauses. -/
noncomputable def incidence (P : Params) (x : Fin 9 → ℝ) : ℝ :=
  P.φ * (P.α₁ * x 1 + x 2 + P.α₂ * x 3 + P.α₃ * x 4 + P.β₁ * x 5 + P.β₂ * x 6 +
    P.β₃ * x 7) * x 0 / ∑ i, x i

/-- **Vector field of the CoVCom9 model.** For the state
`x = (S, E, I, Q, P, H, C, F, R)` (`x 0 = S`, `x 1 = E`, `x 2 = I`, `x 3 = Q`,
`x 4 = P`, `x 5 = H`, `x 6 = C`, `x 7 = F`, `x 8 = R`), the right-hand side of

`S' = Λ + υ₂Q + τR - f - μS`, `E' = f - π_E E`, `I' = ε₁E - π_I I`,
`Q' = ε₂E - π_Q Q`, `P' = γ₁I + υ₁Q - π_P P`,
`H' = ρ₁P + ηC + δ₂F - π_H H`, `C' = ρ₂P + κ₂H - π_C C`,
`F' = ρ₃P + κ₃H - π_F F`, `R' = γ₂I + κ₁H + δ₁F - τR - μR`,
the source's equations (2.3), with `π_E, …, π_F` as in (3.12). The source prints `υ₂U` in
(2.3a) and `δ₂Q` in (2.3f); the field uses `υ₂Q` and `δ₂F`, the outflows of (2.3d) and (2.3h),
as (3.11) and (3.14) do. -/
noncomputable def field (P : Params) (x : Fin 9 → ℝ) : Fin 9 → ℝ :=
  ![P.Λ + P.υ₂ * x 3 + P.τ * x 8 - P.incidence x - P.μ * x 0,
    P.incidence x - P.piE * x 1,
    P.ε₁ * x 1 - P.piI * x 2,
    P.ε₂ * x 1 - P.piQ * x 3,
    P.γ₁ * x 2 + P.υ₁ * x 3 - P.piP * x 4,
    P.ρ₁ * x 4 + P.η * x 6 + P.δ₂ * x 7 - P.piH * x 5,
    P.ρ₂ * x 4 + P.κ₂ * x 5 - P.piC * x 6,
    P.ρ₃ * x 4 + P.κ₃ * x 5 - P.piF * x 7,
    P.γ₂ * x 2 + P.κ₁ * x 5 + P.δ₁ * x 7 - P.τ * x 8 - P.μ * x 8]

/-- The new-infection matrix `F`: the Jacobian of the new infections in
`(E, I, Q, P, H, C, F)` at the disease-free equilibrium. New infections enter
only `E`, so only the first row is nonzero:
`φ (α₁, 1, α₂, α₃, β₁, β₂, β₃)`, since `S / N = 1` there. -/
def newInfectionMatrix (P : Params) : Matrix (Fin 7) (Fin 7) ℝ :=
  !![P.φ * P.α₁, P.φ, P.φ * P.α₂, P.φ * P.α₃, P.φ * P.β₁, P.φ * P.β₂,
    P.φ * P.β₃;
    0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0]

/-- The transfer matrix `V`: the Jacobian of the other transfers in
`(E, I, Q, P, H, C, F)`, with the exit rates on the diagonal and the
off-diagonal transfer rates negated. -/
def transferMatrix (P : Params) : Matrix (Fin 7) (Fin 7) ℝ :=
  !![P.piE, 0, 0, 0, 0, 0, 0;
    (-P.ε₁), P.piI, 0, 0, 0, 0, 0;
    (-P.ε₂), 0, P.piQ, 0, 0, 0, 0;
    0, (-P.γ₁), (-P.υ₁), P.piP, 0, 0, 0;
    0, 0, 0, (-P.ρ₁), P.piH, (-P.η), (-P.δ₂);
    0, 0, 0, (-P.ρ₂), (-P.κ₂), P.piC, 0;
    0, 0, 0, (-P.ρ₃), (-P.κ₃), 0, P.piF]

/-- **Basic reproduction number.** `R₀ = ρ(FV⁻¹)`, the library's
`NextGenerationMatrix.R0` of the new-infection and transfer matrices. -/
noncomputable def R0 (P : Params) : ℝ :=
  MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0 P.newInfectionMatrix
    P.transferMatrix

/-- `Θ = ε₁γ₁/(π_E π_I) + ε₂υ₁/(π_E π_Q)`, the factor common to the `α₃`, `β₁`, `β₂` and `β₃`
terms of (3.15). -/
noncomputable def Theta (P : Params) : ℝ :=
  P.ε₁ * P.γ₁ / (P.piE * P.piI) + P.ε₂ * P.υ₁ / (P.piE * P.piQ)

/-- `Δ = π_H π_C π_F - δ₂κ₃π_C - ηκ₂π_F`: the determinant of the coupled
`(H, C, F)` transfer block. -/
def Delta (P : Params) : ℝ :=
  P.piH * P.piC * P.piF - P.δ₂ * P.κ₃ * P.piC - P.η * P.κ₂ * P.piF

/-- **Closed form (3.15) of the basic reproduction number**:
`φ (α₁/π_E + ε₁/(π_E π_I) + α₂ε₂/(π_E π_Q) + Θ/π_P · (α₃ + β₁(ρ₁π_Cπ_F + δ₂ρ₃π_C + ηρ₂π_F)/Δ +
β₂(ρ₂π_Hπ_F + κ₂ρ₁π_F + δ₂(κ₂ρ₃ - κ₃ρ₂))/Δ + β₃(ρ₃π_Hπ_C + κ₃ρ₁π_C + η(κ₃ρ₂ - κ₂ρ₃))/Δ))`. -/
noncomputable def R0Formula (P : Params) : ℝ :=
  P.φ * (P.α₁ / P.piE + P.ε₁ / (P.piE * P.piI) +
    P.α₂ * P.ε₂ / (P.piE * P.piQ) +
    P.Theta / P.piP * (P.α₃ +
      P.β₁ * (P.ρ₁ * P.piC * P.piF + P.δ₂ * P.ρ₃ * P.piC + P.η * P.ρ₂ * P.piF) /
        P.Delta +
      P.β₂ * (P.ρ₂ * P.piH * P.piF + P.κ₂ * P.ρ₁ * P.piF +
        P.δ₂ * (P.κ₂ * P.ρ₃ - P.κ₃ * P.ρ₂)) / P.Delta +
      P.β₃ * (P.ρ₃ * P.piH * P.piC + P.κ₃ * P.ρ₁ * P.piC +
        P.η * (P.κ₃ * P.ρ₂ - P.κ₂ * P.ρ₃)) / P.Delta))

/-- The disease-free equilibrium `(Λ/μ, 0, 0, 0, 0, 0, 0, 0, 0)`. -/
noncomputable def diseaseFree (P : Params) : Fin 9 → ℝ :=
  ![P.Λ / P.μ, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The region `Ω` of the source's (2.5): the nonnegative orthant with total population
`N ≤ Λ/μ`. -/
def Omega (P : Params) : Set (Fin 9 → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ P.Λ / P.μ}

/-- The epidemiological subset of `Omega` with positive total population.
The zero boundary remains in `Omega`, but is excluded from all solution domains. -/
def OmegaPositive (P : Params) : Set (Fin 9 → ℝ) :=
  {x | x ∈ P.Omega ∧ 0 < ∑ i, x i}

end Params

open Params

/-- **Reproduction number and global stability of the CoVCom9 disease-free
state.** For admissible parameters, the next-generation reproduction number
equals (3.15). Forward integral curves with nonnegative initial compartments
and `N(0) > 0` retain nonnegativity and positive population, and satisfy
`∀ ε > 0, eventually N(t) ≤ Λ/μ + ε`. The positive-population feasible region
`OmegaPositive` is invariant for these curves (Lemmas 1–2).
If `R₀ < 1`, the disease-free equilibrium is Lyapunov stable and attracts every
forward integral curve starting in this region. If `R₀ > 1`, arbitrarily close
feasible initial states have finite solution segments that remain feasible
and escape a fixed neighbourhood (Theorem 1).

Source: Acheampong et al. (2021), equations (2.3), (3.13) and (3.15),
Lemmas 1–2 and Theorem 1, https://doi.org/10.48550/arXiv.2102.02984. -/
theorem_wanted r0_formula_and_diseaseFree_threshold (P : Params)
    (hP : P.Admissible) :
    P.R0 = P.R0Formula ∧
    (∀ x : ℝ → Fin 9 → ℝ, IsIntegralCurveOn x (fun _ => P.field) (Set.Ici 0) →
      (∀ i, 0 ≤ x 0 i) → (0 < ∑ i, x 0 i) →
      ((∀ t, 0 ≤ t → (∀ i, 0 ≤ x t i) ∧ 0 < ∑ i, x t i) ∧
        ∀ ε > 0, ∀ᶠ t in atTop, ∑ i, x t i ≤ P.Λ / P.μ + ε)) ∧
    (∀ x : ℝ → Fin 9 → ℝ, IsIntegralCurveOn x (fun _ => P.field) (Set.Ici 0) →
      x 0 ∈ P.OmegaPositive → ∀ t, 0 ≤ t → x t ∈ P.OmegaPositive) ∧
    (P.R0 < 1 →
      (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → Fin 9 → ℝ,
        IsIntegralCurveOn x (fun _ => P.field) (Set.Ici 0) → x 0 ∈ P.OmegaPositive →
          dist (x 0) P.diseaseFree < δ → ∀ t, 0 ≤ t →
            dist (x t) P.diseaseFree < ε) ∧
      ∀ x : ℝ → Fin 9 → ℝ, IsIntegralCurveOn x (fun _ => P.field) (Set.Ici 0) →
        x 0 ∈ P.OmegaPositive → Tendsto x atTop (𝓝 P.diseaseFree)) ∧
    (1 < P.R0 →
      ∃ ε > 0, ∀ δ > 0, ∃ x₀ : Fin 9 → ℝ, x₀ ∈ P.OmegaPositive ∧
        ‖x₀ - P.diseaseFree‖ < δ ∧
        ∃ T : ℝ, 0 ≤ T ∧ ∃ x : ℝ → Fin 9 → ℝ, x 0 = x₀ ∧
          (∀ t ∈ Set.Icc 0 T, HasDerivAt x (P.field (x t)) t) ∧
          (∀ t ∈ Set.Icc 0 T, x t ∈ P.OmegaPositive) ∧
          ε ≤ ‖x T - P.diseaseFree‖)

end WantedExt.Biology.Epidemiology.CoVCom9DiseaseFreeStabilityWanted
