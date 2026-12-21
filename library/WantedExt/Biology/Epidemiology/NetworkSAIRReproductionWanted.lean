/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Block
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import MathlibExt.Dynamics.DelayEquilibriumStability

/-!
# Reproduction number and instability for the network SAIR model

The next-generation matrix uses the total transfer rate from the asymptomatic class.
The delay enters the dynamics through the transfer term in both infected compartments.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.NetworkSAIR

open MathlibExt.Biology.Epidemiology MathlibExt.Dynamics.DelayEquilibriumStability
open scoped Matrix

/-- **Basic reproduction number of the network SAIR model.** On an uncorrelated network let
`p` be a probability distribution on a finite set `K` of natural degrees. Write `μ` and `μ₂`
for its first and second moments. In each degree class the fractions are ordered as susceptible,
asymptomatic, symptomatic and removed. Transmission rates `β₁, β₂` and the progression rate `m`
are nonnegative, removal rates `γ₁, γ₂` are positive and a fraction `α ∈ [0, 1]` of new cases
enter the asymptomatic class. Progression transfers `m A(t - τ)` from `A` to `I`.

Set `Pᵢⱼ = i j p(j) / μ`, so class `i` has incidence `Sᵢ (P (β₁ A + β₂ I))ᵢ`. At the fully
susceptible equilibrium, with new-infection and transition matrices `F, V` in block order `A, I`,
the spectral radius of `F V⁻¹` is
`(α β₁ / (m + γ₁) + α m β₂ / ((m + γ₁) γ₂) + (1 - α) β₂ / γ₂) μ₂ / μ`.
The three terms count asymptomatic transmission, transmission after progression and transmission
from directly symptomatic cases. Division by zero is zero: if `μ = 0`, the mixing matrix `P` and
the reproduction number are zero.

If this number exceeds one, the equilibrium is Lyapunov unstable for every delay `τ ≥ 0`:
continuous histories arbitrarily close to it on `[-τ, 0]` admit solutions in the class simplices
that escape a fixed neighbourhood in finite time, in the maximum norm. We extend each solution
constantly after its terminal time `T` to test stability only up to `T`; the equations hold on
`[0, T]` with one-sided derivatives at the endpoints. History before `-τ` can be extended
constantly as well.

Source: [C. Liu, X. Wu, R. Niu, X. Wu and R. Fan, *A new SAIR model on complex networks for
analysing the 2019 novel coronavirus (COVID-19)* (Nonlinear Dynamics 101 (2020), §2, system (1),
Table 1, matrices `F` and `V`, Eq. (2) and Theorem 1) (not read; unverified)][liu2020sair]. -/
theorem_wanted reproductionNumber_and_instability (K : Finset ℕ) (p : Convexity.StdSimplex ℝ K)
    (β₁ β₂ α m γ₁ γ₂ : ℝ) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hm : 0 ≤ m) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) :
    let μ := ∑ i : K, (i.val : ℝ) * p.weights i
    let μ₂ := ∑ i : K, (i.val : ℝ) ^ 2 * p.weights i
    let P : Matrix K K ℝ := Matrix.of fun i j => (i.val : ℝ) * j.val * p.weights j / μ
    let E : Matrix K K ℝ := 1
    let F := Matrix.fromBlocks ((α * β₁) • P) ((α * β₂) • P)
      (((1 - α) * β₁) • P) (((1 - α) * β₂) • P)
    let V := Matrix.fromBlocks ((m + γ₁) • E) 0 ((-m) • E) (γ₂ • E)
    let R₀ := NextGenerationMatrix.R0 F V
    R₀ = (α * β₁ / (m + γ₁) + α * m * β₂ / ((m + γ₁) * γ₂) + (1 - α) * β₂ / γ₂) * (μ₂ / μ) ∧
      (1 < R₀ → ∀ τ : ℝ, 0 ≤ τ →
        ¬ IsLyapunovStable (fun x : ℝ → K → Fin 4 → ℝ =>
          Continuous x ∧ (∀ t i, 0 ≤ x t i ∧ ∑ c, x t i c = 1) ∧
          ∃ T > 0, (∀ t ≥ T, x t = x T) ∧
            IsIntegralCurveOn x (fun t y i =>
              let incidence := y i 0 * (P *ᵥ fun j => β₁ * y j 1 + β₂ * y j 2) i
              let transfer := m * x (t - τ) i 1
              ![-incidence, α * incidence - transfer - γ₁ * y i 1,
                (1 - α) * incidence + transfer - γ₂ * y i 2, γ₁ * y i 1 + γ₂ * y i 2])
              (Set.Icc 0 T)) (fun _ => ![1, 0, 0, 0]))

end WantedExt.Biology.Epidemiology.NetworkSAIR
