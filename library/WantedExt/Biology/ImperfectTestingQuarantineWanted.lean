/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

namespace WantedExt.Biology.ImperfectTestingQuarantineWanted

open Matrix

/-- Population, epidemiological rates, and the sensitivity and specificity of the active
infection test (`A`) and antibody test (`B`). -/
structure Parameters where
  N : ℝ
  β : ℝ
  γ : ℝ
  α : ℝ
  ρ : ℝ
  φ : ℝ
  σA : ℝ
  τA : ℝ
  σB : ℝ
  τB : ℝ

/-- The mixing population $N - Q_S - Q_I - Q_R$: the population $N$ minus the three quarantined
compartments. Coordinates are $(S, Q_S, I, Q_I, R, Q_R)$. -/
def mixingPopulation (p : Parameters) (x : Fin 6 → ℝ) : ℝ :=
  p.N - x 1 - x 3 - x 5

/-- **Total population in the imperfect-testing and quarantine model.** The total population in
the six compartments. -/
def totalPopulation (x : Fin 6 → ℝ) : ℝ :=
  x 0 + x 1 + x 2 + x 3 + x 4 + x 5

/-- The diagnostic-test SIR vector field, in coordinate order $(S, Q_S, I, Q_I, R, Q_R)$. With
$M = N - Q_S - Q_I - Q_R$, its components are
$S' = -\beta S I / M + \alpha R + \phi (1 - \tau_B) Q_S - \rho (1 - \tau_A) S$,
$Q_S' = \rho (1 - \tau_A) S - \phi (1 - \tau_B) Q_S$,
$I' = \beta S I / M - \rho \sigma_A I - \gamma I$,
$Q_I' = \rho \sigma_A I - \gamma Q_I$,
$R' = \gamma (I + Q_I) - \rho (1 - \tau_A) R + \phi \sigma_B Q_R - \alpha R$ and
$Q_R' = \rho (1 - \tau_A) R - \phi \sigma_B Q_R$.
Transmission is defined on the domain $M > 0$. -/
noncomputable def vectorField (p : Parameters) (x : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![-p.β * x 0 * x 2 / mixingPopulation p x + p.α * x 4 +
      p.φ * (1 - p.τB) * x 1 - p.ρ * (1 - p.τA) * x 0,
    p.ρ * (1 - p.τA) * x 0 - p.φ * (1 - p.τB) * x 1,
    p.β * x 0 * x 2 / mixingPopulation p x - p.ρ * p.σA * x 2 - p.γ * x 2,
    p.ρ * p.σA * x 2 - p.γ * x 3,
    p.γ * (x 2 + x 3) - p.ρ * (1 - p.τA) * x 4 +
      p.φ * p.σB * x 5 - p.α * x 4,
    p.ρ * (1 - p.τA) * x 4 - p.φ * p.σB * x 5]

/-- **New infections in the imperfect-testing and quarantine model.** Appearance of new
infections in infected coordinates $(I, Q_I)$: the map
$(\beta S I / (N - Q_S - Q_I - Q_R), 0)$, so new infections enter only $I$. -/
noncomputable def newInfections (p : Parameters) (x : Fin 6 → ℝ) : Fin 2 → ℝ :=
  ![p.β * x 0 * x 2 / mixingPopulation p x, 0]

/-- The net transfers other than new infections in the infected coordinates $(I, Q_I)$:
$(\rho \sigma_A I + \gamma I, \gamma Q_I - \rho \sigma_A I)$. -/
def infectionTransfers (p : Parameters) (x : Fin 6 → ℝ) : Fin 2 → ℝ :=
  ![p.ρ * p.σA * x 2 + p.γ * x 2, p.γ * x 3 - p.ρ * p.σA * x 2]

/-- Vary the infected coordinates while holding the four uninfected coordinates fixed. -/
def infectedSlice (x : Fin 6 → ℝ) (z : Fin 2 → ℝ) : Fin 6 → ℝ :=
  ![x 0, x 1, z 0, z 1, x 4, x 5]

/-- The infection Jacobian with respect to $(I, Q_I)$. -/
noncomputable def infectionMatrix (p : Parameters) (x : Fin 6 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  LinearMap.toMatrix'
    (fderiv ℝ (fun z => newInfections p (infectedSlice x z)) ![x 2, x 3]).toLinearMap

/-- The transfer Jacobian with respect to $(I, Q_I)$. -/
noncomputable def transferMatrix (p : Parameters) (x : Fin 6 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  LinearMap.toMatrix'
    (fderiv ℝ (fun z => infectionTransfers p (infectedSlice x z)) ![x 2, x 3]).toLinearMap

/-- **Diagnostic-test SIR model and its basic reproduction number.** The six-compartment
system conserves total population along every solution on a time interval in the nonempty
mixing domain. When the total is $N$, the mixing population is $S + I + R$. A disease-free
state $(S, Q_S, 0, 0, 0, 0)$ with $S > 0$, $Q_S \ge 0$, and $S + Q_S = N$ is an equilibrium
precisely when the susceptible testing flows balance; $(N, 0, 0, 0, 0, 0)$ requires
$\rho(1 - \tau_A) = 0$. The nonnegativity of $Q_S$ expresses that compartments are population
counts. At such an equilibrium, the infection and transfer Jacobians are the displayed $F$ and
$V$, $V$ has positive diagonal and is invertible, and the spectral-radius reproduction number is
$\beta / (\gamma + \rho \sigma_A)$. This expression is nonincreasing in testing rate and
sensitivity, including the degenerate cases with zero transmission or testing. Specificity and
antibody testing enter the quarantine flows but do not enter this reproduction-number formula.

Source: O. Akman, S. Chauhan, A. Ghosh et al., "The hard lessons and shifting modeling trends
of COVID-19 dynamics: multiresolution modeling approach", Bulletin of Mathematical Biology
(2021), "Diagnostic Test Model", system (1) and next-generation computation.
https://doi.org/10.1007/s11538-021-00959-4 -/
theorem_wanted diagnostic_test_model (p : Parameters)
    (hN : 0 < p.N) (hβ : 0 ≤ p.β) (hγ : 0 < p.γ) (hα : 0 ≤ p.α)
    (hρ : 0 ≤ p.ρ) (hφ : 0 ≤ p.φ)
    (hσA : p.σA ∈ Set.Icc 0 1) (hτA : p.τA ∈ Set.Icc 0 1)
    (hσB : p.σB ∈ Set.Icc 0 1) (hτB : p.τB ∈ Set.Icc 0 1) :
    (∀ x : Fin 6 → ℝ, 0 < mixingPopulation p x →
      totalPopulation (vectorField p x) = 0 ∧
      ![vectorField p x 2, vectorField p x 3] = newInfections p x - infectionTransfers p x) ∧
    (∀ (a b : ℝ) (x : ℝ → Fin 6 → ℝ),
      (∀ t ∈ Set.uIcc a b, 0 < mixingPopulation p (x t)) →
      (∀ t ∈ Set.uIcc a b,
        HasDerivWithinAt x (vectorField p (x t)) (Set.uIcc a b) t) →
      ∀ s ∈ Set.uIcc a b, ∀ t ∈ Set.uIcc a b,
        totalPopulation (x s) = totalPopulation (x t)) ∧
    (∀ x : Fin 6 → ℝ, totalPopulation x = p.N →
      mixingPopulation p x = x 0 + x 2 + x 4) ∧
    (vectorField p ![p.N, 0, 0, 0, 0, 0] = 0 ↔ p.ρ * (1 - p.τA) = 0) ∧
    (∀ (S QS : ℝ) (hS : 0 < S) (hQS : 0 ≤ QS) (hpop : S + QS = p.N),
      (vectorField p ![S, QS, 0, 0, 0, 0] = 0 ↔
        p.ρ * (1 - p.τA) * S = p.φ * (1 - p.τB) * QS) ∧
      (p.ρ * (1 - p.τA) * S = p.φ * (1 - p.τB) * QS →
        let x₀ : Fin 6 → ℝ := ![S, QS, 0, 0, 0, 0]
        let F := infectionMatrix p x₀
        let V := transferMatrix p x₀
        0 < mixingPopulation p x₀ ∧
        HasFDerivAt (fun z => newInfections p (infectedSlice x₀ z))
          (LinearMap.toContinuousLinearMap (Matrix.toLin' F)) 0 ∧
        HasFDerivAt (fun z => infectionTransfers p (infectedSlice x₀ z))
          (LinearMap.toContinuousLinearMap (Matrix.toLin' V)) 0 ∧
        F = !![p.β, 0; 0, 0] ∧
        V = !![p.γ + p.ρ * p.σA, 0; -p.ρ * p.σA, p.γ] ∧
        0 < V 0 0 ∧ 0 < V 1 1 ∧ IsUnit V ∧
        F * V⁻¹ = !![p.β / (p.γ + p.ρ * p.σA), 0; 0, 0] ∧
        MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0 F V =
          p.β / (p.γ + p.ρ * p.σA))) ∧
    AntitoneOn (fun ρ : ℝ => p.β / (p.γ + ρ * p.σA)) (Set.Ici 0) ∧
    AntitoneOn (fun σA : ℝ => p.β / (p.γ + p.ρ * σA)) (Set.Icc 0 1)

end WantedExt.Biology.ImperfectTestingQuarantineWanted
