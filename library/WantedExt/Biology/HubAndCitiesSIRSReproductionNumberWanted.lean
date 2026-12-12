/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Diagonal

/-! # Reproduction number of the hub-and-cities SIRS model -/

@[expose] public section

namespace WantedExt.Biology.HubAndCitiesSIRSReproductionNumberWanted

open Filter Set
open scoped Topology

/-- City and transit rates; `α` is the relative travel rate of infectives. -/
structure Params where
  A : ℝ
  μ : ℝ
  γ : ℝ
  η : ℝ
  φ : ℝ
  α : ℝ
  p : ℝ
  γT : ℝ
  ηT : ℝ

/-- Compartment order is susceptible, infected, recovered; `none` is transit and
`some k` is city `k`. -/
abbrev State (N : ℕ) := Fin 3 → Option (Fin N) → ℝ

/-- Population of a city or the transportation system. -/
noncomputable def population {N : ℕ} (x : State N) (k : Option (Fin N)) : ℝ :=
  x 0 k + x 1 k + x 2 k

/-- Right-hand side of the hub-and-cities SIRS system:
`Ṡ_T = -β_T(N_T) S_T I_T + η_T R_T + φ ∑ S_j - p S_T`,
`İ_T = β_T(N_T) S_T I_T - γ_T I_T + αφ ∑ I_j - p I_T`,
`Ṙ_T = γ_T I_T - η_T R_T + φ ∑ R_j - p R_T`, and in city `k`,
`Ṡ_k = A - β(N_k) S_k I_k - (μ + φ) S_k + η R_k + (p/N) S_T`,
`İ_k = β(N_k) S_k I_k - (μ + γ + αφ) I_k + (p/N) I_T`,
`Ṙ_k = γ I_k - (η + μ + φ) R_k + (p/N) R_T`, where `N_T` and `N_k` are the total populations
`S + I + R` in transit and in city `k`, and each sum runs over the `N` cities `j`. -/
noncomputable def field {N : ℕ} (P : Params) (β βT : ℝ → ℝ) (x : State N) : State N :=
  ![fun k => match k with
      | none => -βT (population x none) * x 0 none * x 1 none + P.ηT * x 2 none +
          P.φ * (∑ j : Fin N, x 0 (some j)) - P.p * x 0 none
      | some j => P.A - β (population x (some j)) * x 0 (some j) * x 1 (some j) -
          P.μ * x 0 (some j) + P.η * x 2 (some j) - P.φ * x 0 (some j) +
          P.p / N * x 0 none,
    fun k => match k with
      | none => βT (population x none) * x 0 none * x 1 none - P.γT * x 1 none +
          P.α * P.φ * (∑ j : Fin N, x 1 (some j)) - P.p * x 1 none
      | some j => β (population x (some j)) * x 0 (some j) * x 1 (some j) -
          (P.μ + P.γ + P.α * P.φ) * x 1 (some j) + P.p / N * x 1 none,
    fun k => match k with
      | none => P.γT * x 1 none - P.ηT * x 2 none +
          P.φ * (∑ j : Fin N, x 2 (some j)) - P.p * x 2 none
      | some j => P.γ * x 1 (some j) - (P.η + P.μ + P.φ) * x 2 (some j) +
          P.p / N * x 2 none]

/-- Susceptible transit population at the disease-free equilibrium. -/
noncomputable def transitPopulation (N : ℕ) (P : Params) : ℝ :=
  P.φ * N * P.A / (P.p * P.μ)

/-- Disease-free equilibrium, with city population `A / μ` and no infection or recovery. -/
noncomputable def dfe (N : ℕ) (P : Params) : State N :=
  ![fun k => match k with
      | none => transitPopulation N P
      | some _ => P.A / P.μ,
    0, 0]

/-- `F = diag(β_T(y₀) y₀, β(A/μ) A/μ, …, β(A/μ) A/μ)` with `y₀ = φ N A/(p μ)`, in the order
`(I_T, I₁, …, I_N)`. -/
noncomputable def nextGenF (N : ℕ) (P : Params) (β βT : ℝ → ℝ) :
    Matrix (Option (Fin N)) (Option (Fin N)) ℝ :=
  Matrix.diagonal fun k => match k with
    | none => βT (transitPopulation N P) * transitPopulation N P
    | some _ => β (P.A / P.μ) * (P.A / P.μ)

/-- `V` in the order `(I_T, I₁, …, I_N)`: `V_TT = γ_T + p`, `V_Tk = -αφ`, `V_kT = -p/N`,
`V_kk = μ + γ + αφ`, all other entries `0`. -/
noncomputable def nextGenV (N : ℕ) (P : Params) :
    Matrix (Option (Fin N)) (Option (Fin N)) ℝ :=
  fun i j => match i, j with
    | none, none => P.γT + P.p
    | none, some _ => -P.α * P.φ
    | some _, none => -P.p / N
    | some k, some l => if k = l then P.μ + P.γ + P.α * P.φ else 0

/-- `R₀ = ρ(F V⁻¹)`, the spectral radius of `nextGenF * (nextGenV)⁻¹`. -/
noncomputable def reproductionNumber (N : ℕ) (P : Params) (β βT : ℝ → ℝ) : ℝ :=
  MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0
    (nextGenF N P β βT) (nextGenV N P)

/-- `R* = β(A/μ) A/(μ(μ + γ))`, the reproduction number of an isolated city. -/
noncomputable def isolatedReproductionNumber (P : Params) (β : ℝ → ℝ) : ℝ :=
  β (P.A / P.μ) * P.A / (P.μ * (P.μ + P.γ))

/-- The nonnegative compartment state space. -/
def IsPhysical {N : ℕ} (x : State N) : Prop :=
  ∀ c k, 0 ≤ x c k

/-- A solution on a time interval taking values in the physical state space. -/
def IsPhysicalSolutionOn {N : ℕ} (f : State N → State N) (x : ℝ → State N)
    (s : Set ℝ) : Prop :=
  IsIntegralCurveOn x (fun _ => f) s ∧ ∀ t ∈ s, IsPhysical (x t)

/-- Lyapunov stability on finite solution segments, together with nearby forward solution
existence and attraction of every such forward solution. -/
def IsLocallyAsymptoticallyStable {N : ℕ} (f : State N → State N) (e : State N) : Prop :=
  (∀ ε > 0, ∃ δ > 0, ∀ T ≥ 0, ∀ x : ℝ → State N,
    IsPhysicalSolutionOn f x (Icc 0 T) → ‖x 0 - e‖ < δ →
      ∀ t ∈ Icc 0 T, ‖x t - e‖ < ε) ∧
  ∃ δ > 0, ∀ x₀ : State N, IsPhysical x₀ → ‖x₀ - e‖ < δ →
    (∃ x : ℝ → State N, x 0 = x₀ ∧ IsPhysicalSolutionOn f x (Ici 0)) ∧
    ∀ x : ℝ → State N, x 0 = x₀ → IsPhysicalSolutionOn f x (Ici 0) →
      Tendsto x atTop (𝓝 e)

/-- Physical initial states arbitrarily close to the equilibrium have finite solution
segments escaping a fixed neighbourhood. -/
def IsUnstable {N : ℕ} (f : State N → State N) (e : State N) : Prop :=
  ∃ ε > 0, ∀ δ > 0, ∃ T > 0, ∃ x : ℝ → State N,
    IsPhysicalSolutionOn f x (Icc 0 T) ∧ ‖x 0 - e‖ < δ ∧ ε ≤ ‖x T - e‖

/-- **Reproduction number of the hub-and-cities SIRS model.** The disease-free equilibrium
is locally asymptotically stable below `R₀ = 1` and unstable above it. The four refinements
describe fast transit, few travellers, no infected travellers, and clean transit.

There are finitely many, at least one, identical cities. Recruitment, city mortality, travel
and transit exit are positive; recovery and waning rates may be zero. Contacts are positive
and non-increasing on positive populations. `hβC1` and `hβTC1` explicitly supply sufficient
regularity for the nonlinear threshold: contacts are `C¹` on positive populations, as required
by Lyapunov's indirect method (H. K. Khalil, Nonlinear Systems, 3rd ed., 2002, §4.3,
Theorem 4.7). This regularity is additional to positivity and monotonicity.

Stability is relative to nonnegative compartment states, with forward existence included;
instability uses finite segments. At a zero compartment its derivative is nonnegative,
since all incoming flows are nonnegative. All equilibrium populations are positive, so
no regularity at zero population is needed for these local assertions. There is no assertion
at `R₀ = 1`. For varying `p` or `φ`, the transit contact is evaluated at the varying equilibrium
population. Clean transit means scaling the entire contact function by `ε → 0⁺`.

Source: F. Xu, C. Connell McCluskey and R. Cressman, "Spatial spread of an epidemic through
public transportation systems with a hub", Mathematical Biosciences 246(1) (2013), 164–175,
Eqs. (1), (8), (22)–(32), Theorems 1–4, https://doi.org/10.1016/j.mbs.2013.08.014. -/
public theorem_wanted reproductionNumber_threshold_and_limits
    (N : ℕ) (hN : 0 < N) (P : Params) (β βT : ℝ → ℝ)
    (hA : 0 < P.A) (hμ : 0 < P.μ) (hγ : 0 ≤ P.γ) (hη : 0 ≤ P.η)
    (hφ : 0 < P.φ) (hp : 0 < P.p) (hα : P.α ∈ Icc 0 1)
    (hγT : 0 ≤ P.γT) (hηT : 0 ≤ P.ηT)
    (hβ : ∀ y ∈ Ioi 0, 0 < β y) (hβT : ∀ y ∈ Ioi 0, 0 < βT y)
    (hβmono : AntitoneOn β (Ioi 0)) (hβTmono : AntitoneOn βT (Ioi 0))
    (hβC1 : ContDiffOn ℝ 1 β (Ioi 0)) (hβTC1 : ContDiffOn ℝ 1 βT (Ioi 0)) :
    let Rstar := isolatedReproductionNumber P β
    let transitR := βT (transitPopulation N P) * P.A * N * P.φ /
      (P.μ * P.p * (P.γT + P.p))
    let cleanR := β (P.A / P.μ) * P.A / P.μ *
      (1 / (P.μ + P.γ + P.α * P.φ * P.γT / (P.γT + P.p)))
    field P β βT (dfe N P) = 0 ∧
    (reproductionNumber N P β βT < 1 →
      IsLocallyAsymptoticallyStable (field P β βT) (dfe N P)) ∧
    (1 < reproductionNumber N P β βT → IsUnstable (field P β βT) (dfe N P)) ∧
    (Tendsto (fun y => y * βT y) (𝓝[>] 0) (𝓝 0) →
      Tendsto (fun q => reproductionNumber N { P with p := q } β βT) atTop (𝓝 Rstar) ∧
      (Rstar < 1 → ∀ᶠ q in atTop,
        IsLocallyAsymptoticallyStable (field { P with p := q } β βT)
          (dfe N { P with p := q })) ∧
      (1 < Rstar → ∀ᶠ q in atTop,
        IsUnstable (field { P with p := q } β βT) (dfe N { P with p := q }))) ∧
    (Tendsto (fun y => y * βT y) (𝓝[>] 0) (𝓝 0) →
      Tendsto (fun q => reproductionNumber N { P with φ := q } β βT)
        (𝓝[>] 0) (𝓝 Rstar)) ∧
    Tendsto (fun a => reproductionNumber N { P with α := a } β βT)
      (𝓝[>] 0) (𝓝 (max Rstar transitR)) ∧
    (Rstar < 1 → 1 < transitR → ∀ᶠ a in 𝓝[>] 0,
      IsUnstable (field { P with α := a } β βT) (dfe N { P with α := a })) ∧
    Tendsto (fun ε => reproductionNumber N P β (fun y => ε * βT y))
      (𝓝[>] 0) (𝓝 cleanR) ∧
    cleanR ≤ Rstar ∧
    (0 < P.α * P.φ * P.γT → cleanR < Rstar) ∧
    (P.α * P.φ * P.γT = 0 → cleanR = Rstar)

end WantedExt.Biology.HubAndCitiesSIRSReproductionNumberWanted
