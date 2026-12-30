/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.DelayedCrossImmunity
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.LinearAlgebra.Matrix.Notation
public import MathlibExt.Dynamics.DelayEquilibriumStability

/-!
# Boundary stability in two-strain competition with delayed cross-immunity

The stability assertions concern solutions of the nonlinear delay system. The characteristic
identity is separate: it compares the full delayed determinant to the characteristic polynomial
of the undelayed vector field, not merely the signs of selected roots.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.DelayedCrossImmunityWanted

open Domains.Biology.Epidemiology.DelayedCrossImmunity
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix (R0)
open MathlibExt.Dynamics.DelayEquilibriumStability
open WantedExt.Biology.WilsonCowanStabilityWanted (characteristic jacobian)
open Set

/-- **Equilibria and harmless delay in two-strain competition.** Take positive recruitment `a`,
mortalities `d, d₁, d₂`, recoveries `γ₁, γ₂`, transmissions `β₁, β₂` and delay `τ ≥ 0`.
In the order `(S, I₁, I₂, Rₗ)`, only the input `γ₁ I₁(t - τ)` to the class susceptible again
to strain 2 is delayed. Every continuous bounded nonnegative history on `[-τ, 0]` admits a
forward solution, and all such solutions remain nonnegative and bounded.

* At the disease-free state `E₀ = (a/d, 0, 0, 0)`, the one-compartment next-generation numbers
  are `Rᵢ = a βᵢ / (d (dᵢ + γᵢ))`. Write `f = a β₁ / (d (γ₁ R₁ + d₁))`.
* The only disease-free equilibrium is `E₀`. For each strain `i`, an equilibrium with that
  strain alone present exists exactly for `Rᵢ > 1` and then equals `Eᵢ`: `S = (γᵢ + dᵢ)/βᵢ`,
  `Iᵢ = d (Rᵢ - 1)/βᵢ`, with `Rₗ = γ₁ (R₁ - 1)/β₁` for strain 1 and `Rₗ = 0` for strain 2.
  Both strains occur at equilibrium exactly if `f < R₂ < R₁` and `R₂ < a β₁ / (d d₁)`;
  there `S = (γ₁ + d₁)/β₁`.
* For the indicated histories, `E₀` is locally asymptotically stable if `max R₁ R₂ < 1` and
  Lyapunov unstable if either number exceeds one. For `R₁ > 1`, `E₁` is locally asymptotically
  stable if `R₂ < f` and unstable if `f < R₂`. For `R₂ > 1`, `E₂` is locally asymptotically
  stable if `R₁ < R₂` and unstable if `R₂ < R₁`.
* At every equilibrium lacking at least one strain, the characteristic determinant is the
  same polynomial for every delay, so no characteristic root changes stability with `τ`.
  The strict stability tests above do not classify equality cases.

Source: ATLAS, *Equilibria and harmless delay in the two-strain cross-immunity model*,
Model through Harmless delay, citing [B. Pell, S. Brozak, T. Phan, F. Wu and Y. Kuang,
*The emergence of a virus variant: dynamics of a competition model with cross-immunity time-delay
validated by wastewater surveillance data for COVID-19* (J. Math. Biol. 86 (2023), 63, §2,
system (1), (3)–(7), Propositions 1–4, 6, 8 and 9)][pell2023emergence] (not read; unverified). -/
theorem_wanted equilibria_and_harmless_delay (p : Params) (hp : p.Admissible)
    (τ : ℝ) (hτ : 0 ≤ τ) :
    (∀ φ, IsHistory τ φ → (∃ x, p.IsSolution τ φ x) ∧
      ∀ x, p.IsSolution τ φ x → (∀ t ≥ 0, 0 ≤ x t) ∧ Bornology.IsBounded (x '' Ici 0)) ∧
    R0 !![p.β₁ * p.E₀ 0] !![p.γ₁ + p.d₁] = p.R₁ ∧
    R0 !![p.β₂ * (p.E₀ 0 + p.E₀ 3)] !![p.γ₂ + p.d₂] = p.R₂ ∧
    (∀ e, p.IsEquilibrium e ∧ e 1 = 0 ∧ e 2 = 0 ↔ e = p.E₀) ∧
    (∀ e, p.IsEquilibrium e ∧ 0 < e 1 ∧ e 2 = 0 ↔ 1 < p.R₁ ∧ e = p.E₁) ∧
    (∀ e, p.IsEquilibrium e ∧ e 1 = 0 ∧ 0 < e 2 ↔ 1 < p.R₂ ∧ e = p.E₂) ∧
    ((∃ e, p.IsEquilibrium e ∧ 0 < e 1 ∧ 0 < e 2) ↔
      p.invasionThreshold < p.R₂ ∧ p.R₂ < p.R₁ ∧ p.R₂ < p.a * p.β₁ / (p.d * p.d₁)) ∧
    (∀ e, p.IsEquilibrium e → 0 < e 1 → 0 < e 2 → e 0 = (p.γ₁ + p.d₁) / p.β₁) ∧
    (max p.R₁ p.R₂ < 1 → IsLocallyAsymptoticallyStable (p.IsTrajectory τ) p.E₀) ∧
    (1 < p.R₁ ∨ 1 < p.R₂ → ¬ IsLyapunovStable (p.IsTrajectory τ) p.E₀) ∧
    (1 < p.R₁ →
      (p.R₂ < p.invasionThreshold → IsLocallyAsymptoticallyStable (p.IsTrajectory τ) p.E₁) ∧
      (p.invasionThreshold < p.R₂ → ¬ IsLyapunovStable (p.IsTrajectory τ) p.E₁)) ∧
    (1 < p.R₂ →
      (p.R₁ < p.R₂ → IsLocallyAsymptoticallyStable (p.IsTrajectory τ) p.E₂) ∧
      (p.R₂ < p.R₁ → ¬ IsLyapunovStable (p.IsTrajectory τ) p.E₂)) ∧
    ∀ e, p.IsEquilibrium e → e 1 = 0 ∨ e 2 = 0 → ∀ z : ℂ,
      p.charFun τ e z = (characteristic (jacobian (fun x => p.field x x) e)).eval z

end WantedExt.Biology.Epidemiology.DelayedCrossImmunityWanted
