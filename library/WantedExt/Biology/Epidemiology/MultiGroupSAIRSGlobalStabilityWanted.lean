/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import MathlibExt.Dynamics.EquilibriumStability
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs

/-!
# Global stability of a multi-group SAIRS model with vaccination

Ottaviano, Sensi and Sottile split each of finitely many communities into susceptible,
asymptomatic infectious, symptomatic infectious and recovered fractions. This module states their
positive-invariance, disease-free threshold, endemic-equilibrium, persistence and global-stability
results for the reduced `(S, A, I)` system.

The source's displays (6), (9) and (10) put the receiving-community index `i` in the infected
holding-time factors. The next-generation calculation `F V⁻¹` instead puts the source-community
index `j` there. The definition below uses the repository's next-generation-matrix API and therefore
states the corrected formula from the planned page. The equilibrium fixed-point Jacobian has the
same spectral radius, by the usual `AB`/`BA` similarity with the positive diagonal removal matrix.

The source treats birth/death, progression and symptomatic-recovery rates as positive, while
vaccination, waning and asymptomatic-recovery rates may vanish (in particular its SAIR case has
`γ = 0`, its no-vaccination case has `νᵢ = 0`, and Remark 2 allows `δ_A = 0`). These standing
assumptions are explicit below. Positivity of `δ_I` also prevents the endemic-equilibrium claim from
degenerating: if `δ_A = δ_I = νᵢ = 0`, equilibrium balance forces the recovered fraction to vanish.
The strict hypothesis `0 < μᵢ` ensures uniqueness of the disease-free state; without it
uniqueness is not guaranteed. For example, if
`μᵢ = γ = νᵢ = 0`, every susceptible fraction with `Aᵢ = Iᵢ = 0` is an equilibrium.

Source: S. Ottaviano, M. Sensi and S. Sottile, "Global stability of multi-group SAIRS epidemic
models", *Mathematical Methods in the Applied Sciences* 46(13) (2023), 14045–14071,
https://doi.org/10.1002/mma.9303. The locators below use arXiv:2202.02993v2: model (3),
Assumption 1, Theorems 1, 4–6, 9 and 13–15.
-/

@[expose] public noncomputable section

namespace WantedExt.Biology.Epidemiology.MultiGroupSAIRSGlobalStabilityWanted

open Filter Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A reduced state `(S, A, I)` of the multi-group model: susceptible, asymptomatic infectious and
symptomatic infectious fractions in every group. The recovered fraction is determined by
`Rᵢ = 1 - Sᵢ - Aᵢ - Iᵢ`.

Source: Ottaviano–Sensi–Sottile (2023), systems (1) and (3). -/
abbrev State (ι : Type*) := (ι → ℝ) × (ι → ℝ) × (ι → ℝ)

/-- The susceptible coordinates of a state. -/
abbrev susceptible (x : State ι) : ι → ℝ := x.1

/-- The asymptomatic infectious coordinates of a state. -/
abbrev asymptomatic (x : State ι) : ι → ℝ := x.2.1

/-- The symptomatic infectious coordinates of a state. -/
abbrev symptomatic (x : State ι) : ι → ℝ := x.2.2

/-- The recovered fraction `Rᵢ = 1 - Sᵢ - Aᵢ - Iᵢ` eliminated from system (1) to obtain system
(3). -/
def recovered (x : State ι) (i : ι) : ℝ :=
  1 - susceptible x i - asymptomatic x i - symptomatic x i

/-- Parameters of the multi-group SAIRS model: group-specific birth/death and vaccination rates,
common waning, progression and recovery rates, and the two transmission matrices.

Source: Ottaviano–Sensi–Sottile (2023), Section 2, systems (1) and (3). -/
structure Params (ι : Type*) where
  /-- Birth and natural-death rate `μᵢ`. -/
  mu : ι → ℝ
  /-- Vaccination rate `νᵢ`. -/
  nu : ι → ℝ
  /-- Rate `γ` of loss of immunity. -/
  gamma : ℝ
  /-- Progression rate `α` from asymptomatic to symptomatic infection. -/
  alpha : ℝ
  /-- Recovery rate `δ_A` from asymptomatic infection. -/
  deltaA : ℝ
  /-- Recovery rate `δ_I` from symptomatic infection. -/
  deltaI : ℝ
  /-- Transmission coefficients `βᴬᵢⱼ` from asymptomatic infectives in group `j` to susceptibles
  in group `i`. -/
  betaA : Matrix ι ι ℝ
  /-- Transmission coefficients `βᴵᵢⱼ` from symptomatic infectives in group `j` to susceptibles
  in group `i`. -/
  betaI : Matrix ι ι ℝ

namespace Params

/-- The standing rate and contact hypotheses. Birth/death, progression and symptomatic-recovery
rates are positive; vaccination, waning, asymptomatic recovery and all transmission coefficients
are nonnegative; both transmission matrices are irreducible and have positive diagonal entries.

Source: Ottaviano–Sensi–Sottile (2023), Section 2 and Assumption 1. -/
structure Admissible (P : Params ι) : Prop where
  /-- Every birth/death rate is positive. -/
  mu_pos : ∀ i, 0 < P.mu i
  /-- Every vaccination rate is nonnegative. -/
  nu_nonneg : ∀ i, 0 ≤ P.nu i
  /-- The waning rate is nonnegative. -/
  gamma_nonneg : 0 ≤ P.gamma
  /-- The progression rate is positive. -/
  alpha_pos : 0 < P.alpha
  /-- The asymptomatic recovery rate is nonnegative. -/
  deltaA_nonneg : 0 ≤ P.deltaA
  /-- The symptomatic recovery rate is positive. -/
  deltaI_pos : 0 < P.deltaI
  /-- Asymptomatic transmission coefficients are nonnegative. -/
  betaA_nonneg : ∀ i j, 0 ≤ P.betaA i j
  /-- Symptomatic transmission coefficients are nonnegative. -/
  betaI_nonneg : ∀ i j, 0 ≤ P.betaI i j
  /-- The asymptomatic transmission matrix is irreducible. -/
  betaA_irreducible : P.betaA.IsIrreducible
  /-- The symptomatic transmission matrix is irreducible. -/
  betaI_irreducible : P.betaI.IsIrreducible
  /-- Infection can spread within every group through asymptomatic infectives. -/
  betaA_diag_pos : ∀ i, 0 < P.betaA i i
  /-- Infection can spread within every group through symptomatic infectives. -/
  betaI_diag_pos : ∀ i, 0 < P.betaI i i

/-- The vector field of the reduced system (3). -/
def field (P : Params ι) (x : State ι) : State ι :=
  (fun i => P.mu i - (∑ j, (P.betaA i j * asymptomatic x j +
      P.betaI i j * symptomatic x j)) * susceptible x i -
      (P.mu i + P.nu i + P.gamma) * susceptible x i +
      P.gamma * (1 - asymptomatic x i - symptomatic x i),
    fun i => (∑ j, (P.betaA i j * asymptomatic x j +
      P.betaI i j * symptomatic x j)) * susceptible x i -
      (P.alpha + P.deltaA + P.mu i) * asymptomatic x i,
    fun i => P.alpha * asymptomatic x i -
      (P.deltaI + P.mu i) * symptomatic x i)

/-- An equilibrium is a zero of the vector field. -/
def IsEquilibrium (P : Params ι) (e : State ι) : Prop := P.field e = 0

/-- The positively invariant feasible region `Γ`: all three displayed fractions are nonnegative and
`Sᵢ + Aᵢ + Iᵢ ≤ 1` in every group.

Source: Ottaviano–Sensi–Sottile (2023), equation (3) and Theorem 1. -/
def Feasible (x : State ι) : Prop :=
  ∀ i, 0 ≤ susceptible x i ∧ 0 ≤ asymptomatic x i ∧ 0 ≤ symptomatic x i ∧
    susceptible x i + asymptomatic x i + symptomatic x i ≤ 1

/-- The interior `Γ̊`: `Sᵢ`, `Aᵢ`, `Iᵢ` and the recovered fraction
`1 - Sᵢ - Aᵢ - Iᵢ` are all positive in every group. -/
def Interior (x : State ι) : Prop :=
  ∀ i, 0 < susceptible x i ∧ 0 < asymptomatic x i ∧ 0 < symptomatic x i ∧
    susceptible x i + asymptomatic x i + symptomatic x i < 1

/-- The disease-free equilibrium `(S⁰, 0, 0)`, where
`S⁰ᵢ = (γ + μᵢ) / (γ + μᵢ + νᵢ)`.

Source: Ottaviano–Sensi–Sottile (2023), equation (5). -/
def diseaseFree (P : Params ι) : State ι :=
  (fun i => (P.gamma + P.mu i) / (P.gamma + P.mu i + P.nu i), 0, 0)

/-- Effective new infections generated by an asymptomatic infective, including its possible
progression to the symptomatic class. Entry `(i,j)` is
`S⁰ᵢ (βᴬᵢⱼ + α βᴵᵢⱼ / (δ_I + μⱼ))`.

Source: the next-generation calculation in Ottaviano–Sensi–Sottile (2023), Lemma 2, with the
source-community index in the holding-time factor as required by `F V⁻¹`. -/
def effectiveInfection (P : Params ι) : Matrix ι ι ℝ := fun i j =>
  ((P.gamma + P.mu i) / (P.gamma + P.mu i + P.nu i)) *
    (P.betaA i j + P.alpha * P.betaI i j / (P.deltaI + P.mu j))

/-- The diagonal removal matrix from the asymptomatic classes, with diagonal
`α + δ_A + μⱼ`. -/
def asymptomaticRemoval (P : Params ι) : Matrix ι ι ℝ :=
  Matrix.diagonal fun j => P.alpha + P.deltaA + P.mu j

/-- The basic reproduction number `R₀ = ρ(F V⁻¹)`. Its next-generation matrix has entries

`S⁰ᵢ (βᴬᵢⱼ + α βᴵᵢⱼ / (δ_I + μⱼ)) / (α + δ_A + μⱼ)`.

This corrects the receiving/source index mismatch in displays (6), (9) and (10) of the source.

Source: Ottaviano–Sensi–Sottile (2023), Lemma 2 and equations (6)–(10). -/
def R0 (P : Params ι) : ℝ :=
  MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0
    P.effectiveInfection P.asymptomaticRemoval

/-- A forward solution of system (3) on `[0, ∞)`. -/
def IsSolution (P : Params ι) (x : ℝ → State ι) : Prop :=
  IsIntegralCurveOn x (fun _ => P.field) (Set.Ici 0)

/-- The set `D` is positively invariant and forward solutions are nonvacuous: every initial state in
`D` starts a forward solution, and every forward solution starting in `D` remains there. -/
def IsPositivelyInvariant (P : Params ι) (D : Set (State ι)) : Prop :=
  (∀ x₀ ∈ D, ∃ x : ℝ → State ι, P.IsSolution x ∧ x 0 = x₀) ∧
    ∀ x, P.IsSolution x → x 0 ∈ D → Set.MapsTo x (Set.Ici 0) D

/-- Scalar distance-to-`e` paths of forward solutions starting in `D`. This relation lets the
multi-dimensional model reuse `EquilibriumStability.IsLyapunovStable` and
`EquilibriumStability.IsGloballyStable`: stability of these nonnegative distance paths at zero is
exactly stability of the original state trajectories at `e`. -/
def distanceSolution (P : Params ι) (D : Set (State ι)) (e : State ι)
    (r : ℝ → ℝ) : Prop :=
  ∃ x : ℝ → State ι, P.IsSolution x ∧ x 0 ∈ D ∧ r = fun t => dist (x t) e

/-- Lyapunov stability of `e` relative to initial states in `D`, expressed through the repository's
shared equilibrium-stability definition. -/
abbrev IsLyapunovStable (P : Params ι) (D : Set (State ι)) (e : State ι) : Prop :=
  MathlibExt.Dynamics.EquilibriumStability.IsLyapunovStable
    (P.distanceSolution D e) 0 (Set.Ici 0)

/-- Global asymptotic stability of `e` relative to initial states in `D`: Lyapunov stability and
convergence of every forward solution from `D`, expressed through the repository's shared
`EquilibriumStability.IsGloballyStable` definition. -/
abbrev IsGloballyAsymptoticallyStable (P : Params ι) (D : Set (State ι))
    (e : State ι) : Prop :=
  MathlibExt.Dynamics.EquilibriumStability.IsGloballyStable
    (P.distanceSolution D e) 0 (Set.Ici 0)

/-- There is exactly one equilibrium in the interior `Γ̊`. -/
def HasUniqueEndemicEquilibrium (P : Params ι) : Prop :=
  ∃ e : State ι, Interior e ∧ P.IsEquilibrium e ∧
    ∀ e' : State ι, Interior e' → P.IsEquilibrium e' → e' = e

/-- Uniform persistence as in Definition 12: one `0 < ε < 1`, independent of the solution and the
group, eventually bounds every susceptible, asymptomatic and symptomatic coordinate below. This is
equivalent to the source's liminf formulation after shrinking its positive constant.

Source: Ottaviano–Sensi–Sottile (2023), Definition 12. -/
def IsUniformlyPersistent (P : Params ι) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ x : ℝ → State ι, P.IsSolution x → Interior (x 0) →
    ∀ i, (∀ᶠ t in atTop, ε ≤ susceptible (x t) i) ∧
      (∀ᶠ t in atTop, ε ≤ asymptomatic (x t) i) ∧
      ∀ᶠ t in atTop, ε ≤ symptomatic (x t) i

end Params

open Params

/-- **Global stability of the multi-group SAIRS model with vaccination.** Let `ι` be a finite,
nonempty set of communities and let the parameters satisfy `Admissible`. Then:

1. `Γ` is positively invariant. The disease-free state is an equilibrium, is globally
   asymptotically stable in `Γ` when `R₀ < 1`, and is not Lyapunov stable there when `R₀ > 1`.
   If every vaccination rate vanishes, it is globally asymptotically stable also at `R₀ = 1`.
2. There is a unique equilibrium in `Γ̊` exactly when `R₀ > 1`; in that case the system is uniformly
   persistent.
3. In the permanent-immunity SAIR case `γ = 0`, when `R₀ > 1` the endemic equilibrium is globally
   asymptotically stable in `Γ̊`, with no further parameter condition.
4. If `δ_A = δ_I`, `R₀ > 1`, `δ_A > νᵢ` and
   `(μᵢ + νᵢ) Sᵢ* ≥ γ Rᵢ*` in every group, the endemic equilibrium is globally asymptotically
   stable in `Γ̊`.

The strict demographic hypotheses exclude a continuum of disease-free equilibria. Global stability
uses the shared `EquilibriumStability` definitions through distance-to-equilibrium paths, while the
first clause separately records global forward existence and positive invariance of the full
feasible region.

Source: Ottaviano–Sensi–Sottile (2023), Theorems 1, 4–6, 9 and 13–15. -/
public theorem_wanted global_stability_multigroup_sairs_with_vaccination [Nonempty ι]
    (P : Params ι) (hP : P.Admissible) :
    P.IsPositivelyInvariant {x | Feasible x} ∧
      P.IsEquilibrium P.diseaseFree ∧
      (P.R0 < 1 → P.IsGloballyAsymptoticallyStable {x | Feasible x} P.diseaseFree) ∧
      (1 < P.R0 → ¬ P.IsLyapunovStable {x | Feasible x} P.diseaseFree) ∧
      ((∀ i, P.nu i = 0) → P.R0 ≤ 1 →
        P.IsGloballyAsymptoticallyStable {x | Feasible x} P.diseaseFree) ∧
      (P.HasUniqueEndemicEquilibrium ↔ 1 < P.R0) ∧
      (1 < P.R0 → P.IsUniformlyPersistent) ∧
      (P.gamma = 0 → 1 < P.R0 → ∀ e : State ι,
        Interior e → P.IsEquilibrium e →
          P.IsGloballyAsymptoticallyStable {x | Interior x} e) ∧
      (P.deltaA = P.deltaI → 1 < P.R0 → ∀ e : State ι,
        Interior e → P.IsEquilibrium e →
        (∀ i, P.nu i < P.deltaA) →
        (∀ i, P.gamma * recovered e i ≤ (P.mu i + P.nu i) * susceptible e i) →
          P.IsGloballyAsymptoticallyStable {x | Interior x} e)

end WantedExt.Biology.Epidemiology.MultiGroupSAIRSGlobalStabilityWanted
