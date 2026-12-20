/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.PlanarStability
public import Domains.Biology.Ecology.HostPathogenCoevolution.HostDimorphism
public import Domains.Biology.Ecology.HostPathogenCoevolution.TwoStrains

/-!
# Coevolution of host resistance and pathogen virulence by adaptive dynamics

This module collects, in `Params.coevolution_singularStrategies`, what the modules of
`Domains.Biology.Ecology.HostPathogenCoevolution` prove about the host–pathogen model with
density-dependent mortality `m(N) = m₀ + m₁ N` (`m₀, m₁ > 0`):

* for positive rates `b(x₁), α(x₂), β(x₁ - x₂) > 0`: the infection threshold, and global
  stability of the endemic equilibrium when `R₀ > 1`;
* invasion implies trait substitution: for positive rates, `R₀ > 1`, `b` and `β` (for host
  mutants) or `α` and `β` (for pathogen mutants) continuously differentiable near the resident
  traits, and a resident that is not a singular strategy, every nearby mutant that invades
  replaces the resident;
* the classification of singular strategies of the canonical equation: for `b`, `α`, `β` twice
  continuously differentiable near the singular strategy, `β(x₁ - x₂) > 0` and a Jacobian `J`
  with `det J > 0 > tr J`, continuously stable strategies and evolutionary branching of either
  trait, under the second-derivative conditions of each;
* the loss of convergence stability: if the Jacobian depends on a parameter continuously at
  `p₀`, with `det J > 0` there and `tr J` changing sign from negative to positive at `p₀`, a
  complex-conjugate pair of its eigenvalues crosses the imaginary axis (Yang, Ma and Zu add that
  the canonical equation may then undergo a Hopf bifurcation, which they show numerically; that
  is not proved here);
* after the branching of host resistance, for `β(x₁₁ - x₂), β(x₁₂ - x₂) > 0` unequal: global
  stability of every two-host equilibrium with positive components, and, for rates twice
  continuously differentiable near the traits, continuously stable strategies of the two-host
  community: a singular strategy whose Jacobian is Hurwitz and that meets the second-derivative
  conditions.

## Main results

* `Params.coevolution_singularStrategies`: the conjunction of
  `Params.infection_threshold`, `Params.endemic_globallyAsymptoticallyStable`,
  `Params.hostInvasion_substitution`, `Params.pathogenInvasion_substitution`,
  `Params.continuouslyStable`, `Params.hostBranching`, `Params.pathogenBranching`,
  `MathlibExt.Biology.Dynamics.PlanarStability.eigenvalues_cross_imaginaryAxis` for the
  Jacobian of the canonical equation, `Params.twoHost_globallyAsymptoticallyStable` and
  `Params.twoHost_continuouslyStable`, under the hypotheses of each.

## References

* Y. Yang, C. Ma and J. Zu, *Coevolutionary dynamics of host-pathogen interaction with
  density-dependent mortality*, J. Math. Biol. 85 (2022), article 15; §3.2 for evolutionary
  cycling. <https://doi.org/10.1007/s00285-022-01782-8>
-/

@[expose] public section

open Filter Set Real
open scoped Topology

namespace Domains.Biology.Ecology.HostPathogenCoevolution

open WantedExt.Biology.Ecology.SingularStrategyClassificationWanted (sxx syy)

namespace Params

/-- **Adaptive dynamics of host resistance and pathogen virulence.** In the host–pathogen model
with density-dependent mortality `m(N) = m₀ + m₁ N`, `m₀, m₁ > 0` (`Params`), with host
resistance `x₁`, pathogen virulence `x₂`, birth rate `b`, disease-induced death rate `α` and
transmission rate `β`:

1. *Threshold and global stability.* If `b(x₁), α(x₂), β(x₁ - x₂) > 0`, then `(S₀, 0)`,
   `S₀ = (b(x₁) - m₀) / m₁`, is an equilibrium; the per-capita growth rate of infected hosts
   there, `β(x₁ - x₂) S₀ - α(x₂) - m(S₀)`, is positive iff
   `R₀ = β(x₁ - x₂) (b(x₁) - m₀) / ((b(x₁) + α(x₂)) m₁) > 1`; an equilibrium with `S, I > 0`
   exists iff `R₀ > 1`, and every such equilibrium is `(S*, I*)`; and if `R₀ > 1`, `(S*, I*)` is
   Lyapunov stable relative to the open positive quadrant and attracts every solution starting
   there (`Params.infection_threshold`, `Params.endemic_globallyAsymptoticallyStable`).
2. *Invasion implies substitution of a non-singular resident.* Let `b(x₁), α(x₂), β(x₁ - x₂) > 0`
   and `R₀(x₁, x₂) > 1`.
   * If `b` and `β` are continuously differentiable near `x₁` and `x₁ - x₂` and the resident host
     resistance is not singular, `g₁(x₁, x₂) ≠ 0`, there is `δ > 0` such that every mutant host
     `y₁` with `0 < |y₁ - x₁| < δ` and `f₁(y₁; x₁, x₂) > 0` has `R₀(y₁, x₂) > 1` and
     `f₁(x₁; y₁, x₂) < 0`, and in the two-host model with strains `x₁` and `y₁` the equilibrium
     `(0, S*(y₁, x₂), I*(y₁, x₂))` is Lyapunov stable relative to `{S₁ ≥ 0, S₂ > 0, I > 0}` and
     attracts every solution starting there (`Params.hostInvasion_substitution`).
   * If `α` and `β` are continuously differentiable near `x₂` and `x₁ - x₂` and the resident
     pathogen virulence is not singular, `g₂(x₁, x₂) ≠ 0`, there is `δ > 0` such that every
     mutant pathogen `y₂` with `0 < |y₂ - x₂| < δ` and `f₂(y₂; x₁, x₂) > 0` has `R₀(x₁, y₂) > 1`
     and `f₂(x₂; x₁, y₂) < 0`, and in the two-pathogen model with strains `x₂` and `y₂` the
     equilibrium `(S*(x₁, y₂), 0, I*(x₁, y₂))` is Lyapunov stable relative to
     `{S > 0, I₁ ≥ 0, I₂ > 0}` and attracts every solution starting there
     (`Params.pathogenInvasion_substitution`).
3. *Singular strategies.* Let `b`, `α`, `β` be twice continuously differentiable near `x₁`,
   `x₂`, `x₁ - x₂`, with `β(x₁ - x₂) > 0`, and let `(x₁, x₂)` be a singular strategy,
   `g₁ = g₂ = 0`, at which the Jacobian `J` of the canonical equation (for mutation parameters
   `μ₁, σ₁, μ₂, σ₂`) has `det J > 0` and `tr J < 0`. Then `J` is Hurwitz, and there are
   `δ, C, κ > 0` such that from every initial trait vector within `δ` of `(x₁, x₂)` the
   canonical equation has a solution on `[0, ∞)`, and every such solution satisfies
   `‖x(t) - (x₁, x₂)‖ ≤ C e^{-κ t} ‖x(0) - (x₁, x₂)‖` (sup norm). Moreover:
   * if `b''(x₁) - β''(x₁ - x₂) I* < 0` and `β''(x₁ - x₂) S* - α''(x₂) < 0`, there is `δ > 0`
     such that no mutant host with `0 < |y₁ - x₁| < δ` and no mutant pathogen with
     `0 < |y₂ - x₂| < δ` invades (`Params.continuouslyStable`);
   * if `b''(x₁) - β''(x₁ - x₂) I* > 0`, `∂²f₁/∂x₁² > -∂²f₁/∂y₁²` for the second derivatives of
     `(x, y) ↦ f₁(y; x, x₂)` at `(x₁, x₁)` in the resident trait `x` and in the mutant trait `y`,
     and `β''(x₁ - x₂) S* - α''(x₂) < 0`, there is `δ > 0`
     such that every mutant host with `0 < |y₁ - x₁| < δ` invades, the host strategies `x₁ - e`
     and `x₁ + e` invade each other for `0 < e < δ`, and no mutant pathogen with
     `0 < |y₂ - x₂| < δ` invades (`Params.hostBranching`);
   * symmetrically, if `β''(x₁ - x₂) S* - α''(x₂) > 0`, `∂²f₂/∂x₂² > -∂²f₂/∂y₂²` for the second
     derivatives of `(x, y) ↦ f₂(y; x₁, x)` at `(x₂, x₂)` in the resident and in the mutant trait,
     and `b''(x₁) - β''(x₁ - x₂) I* < 0`, there is `δ > 0`
     such that every mutant pathogen with `0 < |y₂ - x₂| < δ` invades, the pathogen strategies
     `x₂ - e` and `x₂ + e` invade each other for `0 < e < δ`, and no mutant host with
     `0 < |y₁ - x₁| < δ` invades (`Params.pathogenBranching`).
4. *Loss of convergence stability.* For models `P p` and traits `(x₁ p, x₂ p)` depending on a
   parameter `p`, if the Jacobian `J p` of the canonical equation at `(x₁ p, x₂ p)` is
   continuous in `p` at `p₀`, `det J p₀ > 0` and `tr J p` crosses `0` from negative to positive
   at `p₀`, then near `p₀` the eigenvalues of `J p` are a non-real complex-conjugate pair with
   real part `tr J p / 2`, `J p` is Hurwitz before `p₀` and has an eigenvalue with positive real
   part after it, and at `p₀` both eigenvalues are purely imaginary and nonzero
   (`MathlibExt.Biology.Dynamics.PlanarStability.eigenvalues_cross_imaginaryAxis`).
5. *Two host strains.* If `β(x₁₁ - x₂), β(x₁₂ - x₂) > 0` differ, every equilibrium of the
   two-host model with positive components is Lyapunov stable relative to the open positive
   orthant and attracts every solution starting there
   (`Params.twoHost_globallyAsymptoticallyStable`). If `b`, `α`, `β` are twice continuously
   differentiable near `x₁₁`, `x₁₂`, `x₂`, `x₁₁ - x₂`, `x₁₂ - x₂` with
   `β(x₁₁ - x₂) ≠ β(x₁₂ - x₂)`, and `(x₁₁, x₁₂, x₂)` is a singular strategy of the two-host
   canonical equation (for mutation parameters `μ, σ`) whose Jacobian is Hurwitz and at which
   `b''(x₁ᵢ) - β''(x₁ᵢ - x₂) I* < 0` (`i = 1, 2`) and
   `β''(x₁₁ - x₂) S₁* + β''(x₁₂ - x₂) S₂* - α''(x₂) < 0`, then the two-host canonical equation
   converges to it exponentially fast from nearby, as in 3, and for some `δ > 0` no mutant host
   within `δ` of `x₁₁` or of `x₁₂` (other than these) and no mutant pathogen with
   `0 < |y₂ - x₂| < δ` invades (`Params.twoHost_continuouslyStable`).

Yang, Ma and Zu's version: condition (3) and equation (4) (threshold and endemic equilibrium),
Proposition 1 (global stability, for positive rates), Proposition 2 (a successful invasion causes
a trait substitution, for small mutations away from singular strategies), Theorems 1 and 2 (for
positive rates and `R₀ > 1`, with the source's `J₃` read as the Jacobian of the canonical
equation, not as its displayed entries), §3.2 (if convergence stability is lost, the canonical
equation may undergo a Hopf bifurcation, shown numerically), Proposition 3 (global stability
under condition (20); its region `{S₁ ≥ 0, S₂ > 0, I > 0}` is corrected here to the open
orthant) and Theorem 3 (under condition (20)).

Source: Yang, Ma and Zu, J. Math. Biol. 85 (2022) 15, as read in the open-access version
(PMC9309463): condition (3), equation (4), Propositions 1–3, Theorems 1–3 and §3.2. -/
theorem coevolution_singularStrategies :
    -- 1. threshold and global stability
    (∀ (P : Params) (x₁ x₂ : ℝ), 0 < P.b x₁ → 0 < P.α x₂ → 0 < P.β (x₁ - x₂) →
      ((P.b x₁ * ((P.b x₁ - P.m₀) / P.m₁) - P.β (x₁ - x₂) * ((P.b x₁ - P.m₀) / P.m₁) * 0 -
          P.mortality ((P.b x₁ - P.m₀) / P.m₁ + 0) * ((P.b x₁ - P.m₀) / P.m₁) = 0) ∧
        (0 < P.β (x₁ - x₂) * ((P.b x₁ - P.m₀) / P.m₁) - P.α x₂ -
            P.mortality ((P.b x₁ - P.m₀) / P.m₁) ↔ 1 < P.R0 x₁ x₂) ∧
        ((∃ S I : ℝ, 0 < S ∧ 0 < I ∧
            P.b x₁ * S - P.β (x₁ - x₂) * S * I - P.mortality (S + I) * S = 0 ∧
            P.β (x₁ - x₂) * S * I - P.α x₂ * I - P.mortality (S + I) * I = 0) ↔
          1 < P.R0 x₁ x₂) ∧
        ∀ S I : ℝ, 0 < S → 0 < I →
          P.b x₁ * S - P.β (x₁ - x₂) * S * I - P.mortality (S + I) * S = 0 →
          P.β (x₁ - x₂) * S * I - P.α x₂ * I - P.mortality (S + I) * I = 0 →
          S = P.endemicS x₁ x₂ ∧ I = P.endemicI x₁ x₂) ∧
      (1 < P.R0 x₁ x₂ →
        (∀ ε > 0, ∃ δ > 0, ∀ S I : ℝ → ℝ, P.IsSolution x₁ x₂ S I → 0 < S 0 → 0 < I 0 →
          dist (S 0, I 0) (P.endemicS x₁ x₂, P.endemicI x₁ x₂) < δ →
          ∀ t, 0 ≤ t → dist (S t, I t) (P.endemicS x₁ x₂, P.endemicI x₁ x₂) < ε) ∧
        ∀ S I : ℝ → ℝ, P.IsSolution x₁ x₂ S I → 0 < S 0 → 0 < I 0 →
          Tendsto (fun t => (S t, I t)) atTop (𝓝 (P.endemicS x₁ x₂, P.endemicI x₁ x₂)))) ∧
    -- 2. invasion implies substitution
    (∀ (P : Params) (x₁ x₂ : ℝ), 0 < P.b x₁ → 0 < P.α x₂ → 0 < P.β (x₁ - x₂) →
      1 < P.R0 x₁ x₂ →
      (ContDiffAt ℝ 1 P.b x₁ → ContDiffAt ℝ 1 P.β (x₁ - x₂) → P.hostGradient x₁ x₂ ≠ 0 →
        ∃ δ > 0, ∀ y₁, 0 < |y₁ - x₁| → |y₁ - x₁| < δ → 0 < P.hostFitness y₁ x₁ x₂ →
          1 < P.R0 y₁ x₂ ∧ P.hostFitness x₁ y₁ x₂ < 0 ∧
          (∀ ε > 0, ∃ δ' > 0, ∀ S₁ S₂ I : ℝ → ℝ, P.IsSolutionTwoHosts x₁ y₁ x₂ S₁ S₂ I →
            0 ≤ S₁ 0 → 0 < S₂ 0 → 0 < I 0 →
            dist (S₁ 0, S₂ 0, I 0) (0, P.endemicS y₁ x₂, P.endemicI y₁ x₂) < δ' →
            ∀ t, 0 ≤ t → dist (S₁ t, S₂ t, I t) (0, P.endemicS y₁ x₂, P.endemicI y₁ x₂) < ε) ∧
          ∀ S₁ S₂ I : ℝ → ℝ, P.IsSolutionTwoHosts x₁ y₁ x₂ S₁ S₂ I →
            0 ≤ S₁ 0 → 0 < S₂ 0 → 0 < I 0 →
            Tendsto (fun t => (S₁ t, S₂ t, I t)) atTop
              (𝓝 (0, P.endemicS y₁ x₂, P.endemicI y₁ x₂))) ∧
      (ContDiffAt ℝ 1 P.α x₂ → ContDiffAt ℝ 1 P.β (x₁ - x₂) → P.pathogenGradient x₁ x₂ ≠ 0 →
        ∃ δ > 0, ∀ y₂, 0 < |y₂ - x₂| → |y₂ - x₂| < δ → 0 < P.pathogenFitness y₂ x₁ x₂ →
          1 < P.R0 x₁ y₂ ∧ P.pathogenFitness x₂ x₁ y₂ < 0 ∧
          (∀ ε > 0, ∃ δ' > 0, ∀ S I₁ I₂ : ℝ → ℝ, P.IsSolutionTwoPathogens x₁ x₂ y₂ S I₁ I₂ →
            0 < S 0 → 0 ≤ I₁ 0 → 0 < I₂ 0 →
            dist (S 0, I₁ 0, I₂ 0) (P.endemicS x₁ y₂, 0, P.endemicI x₁ y₂) < δ' →
            ∀ t, 0 ≤ t → dist (S t, I₁ t, I₂ t) (P.endemicS x₁ y₂, 0, P.endemicI x₁ y₂) < ε) ∧
          ∀ S I₁ I₂ : ℝ → ℝ, P.IsSolutionTwoPathogens x₁ x₂ y₂ S I₁ I₂ →
            0 < S 0 → 0 ≤ I₁ 0 → 0 < I₂ 0 →
            Tendsto (fun t => (S t, I₁ t, I₂ t)) atTop
              (𝓝 (P.endemicS x₁ y₂, 0, P.endemicI x₁ y₂)))) ∧
    -- 3. classification of singular strategies
    (∀ (P : Params) (x₁ x₂ μ₁ σ₁ μ₂ σ₂ : ℝ), ContDiffAt ℝ 2 P.b x₁ → ContDiffAt ℝ 2 P.α x₂ →
      ContDiffAt ℝ 2 P.β (x₁ - x₂) → 0 < P.β (x₁ - x₂) →
      P.hostGradient x₁ x₂ = 0 → P.pathogenGradient x₁ x₂ = 0 →
      0 < (P.canonicalJacobian μ₁ σ₁ μ₂ σ₂ ![x₁, x₂]).det →
      (P.canonicalJacobian μ₁ σ₁ μ₂ σ₂ ![x₁, x₂]).trace < 0 →
      (P.canonicalJacobian μ₁ σ₁ μ₂ σ₂ ![x₁, x₂]).IsHurwitz ∧
      (∃ δ C κ : ℝ, 0 < δ ∧ 0 < C ∧ 0 < κ ∧ ∀ x₀ : Fin 2 → ℝ, ‖x₀ - ![x₁, x₂]‖ < δ →
        (∃ x : ℝ → Fin 2 → ℝ, x 0 = x₀ ∧
          ∀ t, 0 ≤ t → HasDerivAt x (P.canonicalField μ₁ σ₁ μ₂ σ₂ (x t)) t) ∧
        ∀ x : ℝ → Fin 2 → ℝ,
          (∀ t, 0 ≤ t → HasDerivAt x (P.canonicalField μ₁ σ₁ μ₂ σ₂ (x t)) t) →
          x 0 = x₀ → ∀ t, 0 ≤ t → ‖x t - ![x₁, x₂]‖ ≤ C * exp (-(κ * t)) * ‖x₀ - ![x₁, x₂]‖) ∧
      (deriv (deriv P.b) x₁ - deriv (deriv P.β) (x₁ - x₂) * P.endemicI x₁ x₂ < 0 →
        deriv (deriv P.β) (x₁ - x₂) * P.endemicS x₁ x₂ - deriv (deriv P.α) x₂ < 0 →
        ∃ δ > 0, (∀ y, 0 < |y - x₁| → |y - x₁| < δ → P.hostFitness y x₁ x₂ < 0) ∧
          ∀ y, 0 < |y - x₂| → |y - x₂| < δ → P.pathogenFitness y x₁ x₂ < 0) ∧
      (0 < deriv (deriv P.b) x₁ - deriv (deriv P.β) (x₁ - x₂) * P.endemicI x₁ x₂ →
        -syy (fun x y => P.hostFitness y x x₂) x₁ x₁ <
          sxx (fun x y => P.hostFitness y x x₂) x₁ x₁ →
        deriv (deriv P.β) (x₁ - x₂) * P.endemicS x₁ x₂ - deriv (deriv P.α) x₂ < 0 →
        ∃ δ > 0, (∀ y, 0 < |y - x₁| → |y - x₁| < δ → 0 < P.hostFitness y x₁ x₂) ∧
          (∀ e, 0 < e → e < δ →
            0 < P.hostFitness (x₁ + e) (x₁ - e) x₂ ∧ 0 < P.hostFitness (x₁ - e) (x₁ + e) x₂) ∧
          ∀ y, 0 < |y - x₂| → |y - x₂| < δ → P.pathogenFitness y x₁ x₂ < 0) ∧
      (0 < deriv (deriv P.β) (x₁ - x₂) * P.endemicS x₁ x₂ - deriv (deriv P.α) x₂ →
        -syy (fun x y => P.pathogenFitness y x₁ x) x₂ x₂ <
          sxx (fun x y => P.pathogenFitness y x₁ x) x₂ x₂ →
        deriv (deriv P.b) x₁ - deriv (deriv P.β) (x₁ - x₂) * P.endemicI x₁ x₂ < 0 →
        ∃ δ > 0, (∀ y, 0 < |y - x₂| → |y - x₂| < δ → 0 < P.pathogenFitness y x₁ x₂) ∧
          (∀ e, 0 < e → e < δ →
            0 < P.pathogenFitness (x₂ + e) x₁ (x₂ - e) ∧
              0 < P.pathogenFitness (x₂ - e) x₁ (x₂ + e)) ∧
          ∀ y, 0 < |y - x₁| → |y - x₁| < δ → P.hostFitness y x₁ x₂ < 0)) ∧
    -- 4. loss of convergence stability
    (∀ (Pf : ℝ → Params) (x₁ x₂ : ℝ → ℝ) (μ₁ σ₁ μ₂ σ₂ p₀ : ℝ)
      (J : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ p, J p = (Pf p).canonicalJacobian μ₁ σ₁ μ₂ σ₂ ![x₁ p, x₂ p]) →
      ContinuousAt J p₀ → 0 < (J p₀).det → (J p₀).trace = 0 →
      (∀ᶠ p in 𝓝[<] p₀, (J p).trace < 0) → (∀ᶠ p in 𝓝[>] p₀, 0 < (J p).trace) →
      (∀ᶠ p in 𝓝 p₀, ∃ z : ℂ, z.im ≠ 0 ∧ z.re = (J p).trace / 2 ∧
          ∀ w : ℂ, w ∈ spectrum ℂ ((J p).map (algebraMap ℝ ℂ)) ↔ w = z ∨ w = starRingEnd ℂ z) ∧
        (∀ᶠ p in 𝓝[<] p₀, (J p).IsHurwitz) ∧
        (∀ᶠ p in 𝓝[>] p₀, ¬ (J p).IsHurwitz ∧
          ∃ w ∈ spectrum ℂ ((J p).map (algebraMap ℝ ℂ)), 0 < w.re) ∧
        ∀ w ∈ spectrum ℂ ((J p₀).map (algebraMap ℝ ℂ)), w.re = 0 ∧ w.im ≠ 0) ∧
    -- 5. two host strains
    (∀ (P : Params) (x₁₁ x₁₂ x₂ a₁ a₂ c : ℝ), 0 < P.β (x₁₁ - x₂) → 0 < P.β (x₁₂ - x₂) →
      P.β (x₁₁ - x₂) ≠ P.β (x₁₂ - x₂) → 0 < a₁ → 0 < a₂ → 0 < c →
      P.b x₁₁ * a₁ - P.β (x₁₁ - x₂) * a₁ * c - P.mortality (a₁ + a₂ + c) * a₁ = 0 →
      P.b x₁₂ * a₂ - P.β (x₁₂ - x₂) * a₂ * c - P.mortality (a₁ + a₂ + c) * a₂ = 0 →
      P.β (x₁₁ - x₂) * a₁ * c + P.β (x₁₂ - x₂) * a₂ * c - P.α x₂ * c -
        P.mortality (a₁ + a₂ + c) * c = 0 →
      (∀ ε > 0, ∃ δ > 0, ∀ S₁ S₂ I : ℝ → ℝ, P.IsSolutionTwoHosts x₁₁ x₁₂ x₂ S₁ S₂ I →
        0 < S₁ 0 → 0 < S₂ 0 → 0 < I 0 → dist (S₁ 0, S₂ 0, I 0) (a₁, a₂, c) < δ →
        ∀ t, 0 ≤ t → dist (S₁ t, S₂ t, I t) (a₁, a₂, c) < ε) ∧
      ∀ S₁ S₂ I : ℝ → ℝ, P.IsSolutionTwoHosts x₁₁ x₁₂ x₂ S₁ S₂ I →
        0 < S₁ 0 → 0 < S₂ 0 → 0 < I 0 →
        Tendsto (fun t => (S₁ t, S₂ t, I t)) atTop (𝓝 (a₁, a₂, c))) ∧
    (∀ (P : Params) (x₁₁ x₁₂ x₂ : ℝ) (μ σ : Fin 3 → ℝ), ContDiffAt ℝ 2 P.b x₁₁ →
      ContDiffAt ℝ 2 P.b x₁₂ → ContDiffAt ℝ 2 P.α x₂ → ContDiffAt ℝ 2 P.β (x₁₁ - x₂) →
      ContDiffAt ℝ 2 P.β (x₁₂ - x₂) → P.β (x₁₁ - x₂) ≠ P.β (x₁₂ - x₂) →
      deriv (fun y => P.twoHostHostFitness y x₁₁ x₁₂ x₂) x₁₁ = 0 →
      deriv (fun y => P.twoHostHostFitness y x₁₁ x₁₂ x₂) x₁₂ = 0 →
      deriv (fun y => P.twoHostPathogenFitness y x₁₁ x₁₂ x₂) x₂ = 0 →
      (P.twoHostCanonicalJacobian μ σ ![x₁₁, x₁₂, x₂]).IsHurwitz →
      deriv (deriv P.b) x₁₁ - deriv (deriv P.β) (x₁₁ - x₂) * P.twoHostI x₁₁ x₁₂ x₂ < 0 →
      deriv (deriv P.b) x₁₂ - deriv (deriv P.β) (x₁₂ - x₂) * P.twoHostI x₁₁ x₁₂ x₂ < 0 →
      deriv (deriv P.β) (x₁₁ - x₂) * P.twoHostS₁ x₁₁ x₁₂ x₂ +
        deriv (deriv P.β) (x₁₂ - x₂) * P.twoHostS₂ x₁₁ x₁₂ x₂ - deriv (deriv P.α) x₂ < 0 →
      (∃ δ C κ : ℝ, 0 < δ ∧ 0 < C ∧ 0 < κ ∧ ∀ x₀ : Fin 3 → ℝ, ‖x₀ - ![x₁₁, x₁₂, x₂]‖ < δ →
        (∃ x : ℝ → Fin 3 → ℝ, x 0 = x₀ ∧
          ∀ t, 0 ≤ t → HasDerivAt x (P.twoHostCanonicalField μ σ (x t)) t) ∧
        ∀ x : ℝ → Fin 3 → ℝ, (∀ t, 0 ≤ t → HasDerivAt x (P.twoHostCanonicalField μ σ (x t)) t) →
          x 0 = x₀ → ∀ t, 0 ≤ t →
            ‖x t - ![x₁₁, x₁₂, x₂]‖ ≤ C * exp (-(κ * t)) * ‖x₀ - ![x₁₁, x₁₂, x₂]‖) ∧
      ∃ δ > 0, (∀ y, 0 < |y - x₁₁| → |y - x₁₁| < δ → P.twoHostHostFitness y x₁₁ x₁₂ x₂ < 0) ∧
        (∀ y, 0 < |y - x₁₂| → |y - x₁₂| < δ → P.twoHostHostFitness y x₁₁ x₁₂ x₂ < 0) ∧
        ∀ y, 0 < |y - x₂| → |y - x₂| < δ → P.twoHostPathogenFitness y x₁₁ x₁₂ x₂ < 0) := by
  refine ⟨fun P x₁ x₂ hb hα hβ => ⟨infection_threshold hb hα hβ,
      endemic_globallyAsymptoticallyStable hb hα hβ⟩,
    fun P x₁ x₂ hb0 hα0 hβ0 hR => ⟨fun hb hβ => hostInvasion_substitution hb hβ hb0 hα0 hβ0 hR,
      fun hα hβ => pathogenInvasion_substitution hα hβ hb0 hα0 hβ0 hR⟩,
    fun P x₁ x₂ μ₁ σ₁ μ₂ σ₂ hb hα hβ hβ0 hg₁ hg₂ hdet htr => ?_,
    fun Pf x₁ x₂ μ₁ σ₁ μ₂ σ₂ p₀ J _ hJ hdet htr hneg hpos =>
      MathlibExt.Biology.Dynamics.PlanarStability.eigenvalues_cross_imaginaryAxis hJ hdet htr
        hneg hpos,
    fun P x₁₁ x₁₂ x₂ a₁ a₂ c hβ₁ hβ₂ hβ ha₁ ha₂ hc e₁ e₂ e₃ =>
      twoHost_globallyAsymptoticallyStable hβ₁ hβ₂ hβ ha₁ ha₂ hc e₁ e₂ e₃,
    fun P x₁₁ x₁₂ x₂ μ σ hb₁ hb₂ hα hβ₁ hβ₂ hβ hg₁₁ hg₁₂ hg₂ hJ h₁ h₂ h₃ =>
      twoHost_continuouslyStable hb₁ hb₂ hα hβ₁ hβ₂ hβ hg₁₁ hg₁₂ hg₂ hJ h₁ h₂ h₃⟩
  have hJ := (MathlibExt.Biology.Dynamics.PlanarStability.isHurwitz_iff_trace_neg_and_det_pos
    _).2 ⟨htr, hdet⟩
  refine ⟨hJ, canonical_decay hb hα hβ hβ0.ne' hg₁ hg₂ hJ, fun h₁ h₂ => ?_, fun h₁ hmut h₂ => ?_,
    fun h₂ hmut h₁ => ?_⟩
  · exact (continuouslyStable hb hα hβ hβ0 hg₁ hg₂ hdet htr h₁ h₂).2.2
  · exact (hostBranching hb hα hβ hβ0 hg₁ hg₂ hdet htr h₁ hmut h₂).2.2
  · exact (pathogenBranching hb hα hβ hβ0 hg₁ hg₂ hdet htr h₂ hmut h₁).2.2

end Params

end Domains.Biology.Ecology.HostPathogenCoevolution
