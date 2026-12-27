/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.SIR
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Order.Basic

/-!
# Gaussian self-similar reduction of the heterogeneous SIR model

Self-similar reduction of the trait-heterogeneous SIR model with social diffusion:
under a quadratic transmission rate, linear background drift and trait-independent
diffusion, the PDE system admits exact truncated-Gaussian solutions whose parameters
solve a closed ODE system.
-/

@[expose] public section

namespace WantedExt.Biology.HeterogeneousSIRSelfSimilarWanted

open MeasureTheory Filter
open scoped Topology

/-- The self-similar profile `φ(A) = √(2/π) e^{-A²/2}`. -/
noncomputable def gaussProfile (A : ℝ) : ℝ :=
  Real.sqrt (2 / Real.pi) * Real.exp (-(A ^ 2 / 2))

/-- The self-similar ansatz `S(t, a) = S(t) / λ(t) * φ(a / λ(t))`. -/
noncomputable def selfSimilarDensity (S lam : ℝ → ℝ) (t a : ℝ) : ℝ :=
  S t / lam t * gaussProfile (a / lam t)

/-- The population-average transmission rate `β̄(t) = β₀ + β₁ λ(t)²`. -/
noncomputable def meanTransmission (β₀ β₁ : ℝ) (lam : ℝ → ℝ) (t : ℝ) : ℝ :=
  β₀ + β₁ * lam t ^ 2

/-- `(S, λ, I, R)` solves the self-similar ODE system with baseline transmission `β₀`,
heterogeneity coefficient `β₁`, removal rate `γ` and population size `N`, background drift
rate `μ₀` and diffusion coefficient `D`: `S' = -S I β̄ / N`,
`λ' = -I β₁ λ³ / N - μ₀ λ + D / λ`, `I' = S I β̄ / N - γ I`, `R' = γ I`, where
`β̄ = β₀ + β₁ λ²`, for all times `t ≥ 0` (derivatives in the sense of `HasDerivAt`). -/
structure IsSelfSimilarODE (β₀ β₁ γ N : ℝ) (μ₀ D : ℝ → ℝ)
    (S lam I R : ℝ → ℝ) : Prop where
  /-- Total susceptibles are infected at rate `S I β̄ / N`. -/
  hasDerivAt_total : ∀ t, 0 ≤ t →
    HasDerivAt S (-(S t * I t * (β₀ + β₁ * lam t ^ 2) / N)) t
  /-- The trait scale is depleted by the epidemic, relaxed by the drift and replenished
  by diffusion. -/
  hasDerivAt_scale : ∀ t, 0 ≤ t →
    HasDerivAt lam (-(I t * β₁ * lam t ^ 3 / N) - μ₀ t * lam t + D t / lam t) t
  /-- Infectives gain new infections and are removed at rate `γ`. -/
  hasDerivAt_infected : ∀ t, 0 ≤ t →
    HasDerivAt I (S t * I t * (β₀ + β₁ * lam t ^ 2) / N - γ * I t) t
  /-- Removed individuals accumulate at rate `γ I`. -/
  hasDerivAt_removed : ∀ t, 0 ≤ t → HasDerivAt R (γ * I t) t

/-- `(Sd, I, R)` solves the heterogeneous SIR system with quadratic transmission
`β(a) = β₀ + β₁ a²`, removal rate `γ`, population size `N`, linear background drift
`μ_b(t, a) = -μ₀(t) a` and trait-independent diffusion `σ² / 2 = D(t)`: the density equation
`∂_t S = -β(a) I S / N + μ₀ S + μ₀ a ∂_a S + D ∂_a² S` on `a > 0`, the infected equation
with `∫ β(a) S(t, a) da` over `a > 0`, `R' = γ I`, and the Neumann boundary condition
`∂_a S = 0` at `a = 0`, for all times `t ≥ 0`. The trait derivatives `∂_a` and `∂_a²` are
`deriv`, which is `0` at points where the profile `Sd t` is not differentiable, and the Neumann
condition reads the two-sided `deriv (Sd t) 0`, which depends on the values of `Sd t` for
`a < 0`; no differentiability is required. -/
structure IsHeterogeneousSolution (β₀ β₁ γ N : ℝ) (μ₀ D : ℝ → ℝ)
    (Sd : ℝ → ℝ → ℝ) (I R : ℝ → ℝ) : Prop where
  /-- The susceptible density satisfies the Fokker–Planck equation with epidemic
  depletion. -/
  hasDerivAt_density : ∀ t, 0 ≤ t → ∀ a, 0 < a →
    HasDerivAt (fun s => Sd s a)
      (-((β₀ + β₁ * a ^ 2) * I t * Sd t a / N) + μ₀ t * Sd t a
        + μ₀ t * a * deriv (Sd t) a + D t * deriv (deriv (Sd t)) a) t
  /-- Infectives grow with the population-average transmission rate. -/
  hasDerivAt_infected : ∀ t, 0 ≤ t →
    HasDerivAt I
      (I t * ((∫ a in Set.Ioi (0 : ℝ), (β₀ + β₁ * a ^ 2) * Sd t a) / N - γ)) t
  /-- Removed individuals accumulate at rate `γ I`. -/
  hasDerivAt_removed : ∀ t, 0 ≤ t → HasDerivAt R (γ * I t) t
  /-- No-flux boundary condition at `a = 0`. -/
  boundary_neumann : ∀ t, 0 ≤ t → deriv (Sd t) 0 = 0

/-- **Gaussian self-similar reduction of the heterogeneous SIR model (existence form).** Assume the
diffusion satisfies `σ² / 2 = D(t) ≥ 0` independently of the trait `a`, the transmission rate is
quadratic, `β(a) = β₀ + β₁ a²` with `β₀, β₁ ≥ 0`, and the background drift is linear,
`μ_b(t, a) = -μ₀(t) a`. Then, for every
admissible initial state — compartment values `S0, I0, R0 ≥ 0` and a positive initial Gaussian scale
`lam0 > 0` — there exist trajectories `(S, λ, I, R)` matching those values, with `λ > 0` on
`[0, ∞)`, that solve the self-similar ODE system (`IsSelfSimilarODE`): the ansatz
`S(t, a) = S(t) / λ(t) * φ(a / λ(t))` with `φ(A) = √(2/π) e^{-A²/2}` then satisfies the density
equation, the infected equation with `∫ β(a) S(t, a) da = S (β₀ + β₁ λ²)`, and the Neumann boundary
condition (`IsHeterogeneousSolution`). The population-average transmission rate
`β̄(t) = β₀ + β₁ λ(t)²` satisfies `β̄' = -2I/N (β̄ - β₀)² - 2μ₀ (β̄ - β₀) + 2Dβ₁`, and when
`β₁ = 0`, or when `β̄(0) = β₀` and `D = 0`, `(S, I, R)` is a classical SIR solution (`IsSolution`
with `β₀`). The hypotheses are `N > 0`, `γ > 0`, `D ≥ 0` (that is, `D = σ² / 2`), the continuity of
`μ₀` and `D` on `[0, ∞)` (the source works with smooth coefficients) and the nonnegativity of the
initial compartments; the coefficient boundary condition `μ_b - ½ ∂_a σ² = 0` holds identically
under the specializations.

Source: H. Berestycki, B. Desjardins, J. S. Weitz and J.-M. Oury, "Epidemic modeling with
heterogeneity and social diffusion", Journal of Mathematical Biology 86 (2023), article 60,
sections 2.3 and 4, Equations (11), (26) and (27),
https://doi.org/10.1007/s00285-022-01861-w. -/
public theorem_wanted gaussian_self_similar_reduction
    {β₀ β₁ γ N : ℝ} {μ₀ D : ℝ → ℝ}
    (hN : 0 < N) (hγ : 0 < γ) (hβ₀ : 0 ≤ β₀) (hβ₁ : 0 ≤ β₁)
    (hD : ∀ t, 0 ≤ t → 0 ≤ D t)
    (hμ₀ : ContinuousOn μ₀ (Set.Ici 0))
    (hDc : ContinuousOn D (Set.Ici 0))
    (S0 lam0 I0 R0 : ℝ) (hS0 : 0 ≤ S0) (hlam0 : 0 < lam0) (hI0 : 0 ≤ I0)
    (hR0 : 0 ≤ R0) :
    ∃ S lam I R : ℝ → ℝ,
      S 0 = S0 ∧
      lam 0 = lam0 ∧
      I 0 = I0 ∧
      R 0 = R0 ∧
      (∀ t, 0 ≤ t → 0 < lam t) ∧
      IsSelfSimilarODE β₀ β₁ γ N μ₀ D S lam I R ∧
      IsHeterogeneousSolution β₀ β₁ γ N μ₀ D (selfSimilarDensity S lam) I R ∧
      (∀ t, 0 ≤ t → HasDerivAt (meanTransmission β₀ β₁ lam)
        (-(2 * I t / N) * (meanTransmission β₀ β₁ lam t - β₀) ^ 2
          - 2 * μ₀ t * (meanTransmission β₀ β₁ lam t - β₀) + 2 * D t * β₁) t) ∧
      ((β₁ = 0 ∨ (meanTransmission β₀ β₁ lam 0 = β₀ ∧ ∀ t, 0 ≤ t → D t = 0)) →
        MathlibExt.Biology.Epidemiology.SIR.IsSolution β₀ γ N S I R)

/-- **Long-time behavior of the reduced heterogeneous SIR model.** Take the reduced model
`IsSelfSimilarODE` with population size `N = 1`, constant drift rate `μ₀ ≥ 0` and constant
diffusion coefficient `D ≥ 0`, baseline transmission `β₀ ≥ 0`, heterogeneity coefficient
`β₁ > 0` and removal rate `γ > 0`, with `λ > 0` on `[0, ∞)` (as in the reduction), initial
values `S 0 > 0`, `I 0 > 0`, `R 0 = 0`, `S 0 + I 0 = 1`, `β̄ 0 ≥ β₀`, and average transmission
rate `β̄ = meanTransmission β₀ β₁ lam = β₀ + β₁ λ²`. The source's standing assumptions
`β₀ ≥ 0`, `μ₀ ≥ 0`, `D ≥ 0` and `β̄ 0 ≥ β₀` (the last implied by `β₁ > 0`) are kept, though the
statement holds without them, so they are named `_hβ₀`, `_hμ₀`, `_hD` and `_hmean0`. Then:

1. `β̄ t ≥ β₀` for all `t ≥ 0`, and `(S, I, R) → (S∞, 0, R∞)` with `S∞ ∈ [0, 1)`, `R∞ ∈ (0, 1]` and
   `S∞ + R∞ = 1`.
2. If `μ₀ > 0`, then `β̄` stays bounded and converges to `β̄∞ = β₀ + D β₁ / μ₀`, and
   `β̄∞ S∞ ≤ γ`.
3. If `μ₀ = 0` and `D > 0`, then `β̄ t → +∞`, `S∞ = 0` and `R∞ = 1`.
4. If `μ₀ > 0` and `D = 0`, then `β̄` is nonincreasing on `[0, ∞)` and converges to `β₀`; if
   moreover `β̄ 0 * S 0 > γ`, then `I` has a unique maximum on `[0, ∞)`; and, for every solution
   `(S^a, I^a, R^a)` of the classical SIR system (`MathlibExt.Biology.Epidemiology.SIR.IsSolution`
   with `N = 1`) with the same `γ`, initial values `S 0`, `I 0`, `R 0 = 0` and transmission rate
   `β̄ 0`, and every solution `(S^b, I^b, R^b)` with the same data and transmission rate `β₀`,
   whose susceptible components converge to `S∞^a` and `S∞^b` (the final susceptible fractions
   `S_∞^{SIR, β̄(0)}` and `S_∞^{SIR, β₀}`), one has `S∞^a ≤ S∞ ≤ S∞^b`.

The limits in parts 2–4 are those `S∞`, `R∞` of part 1. Time derivatives are in the sense of
`HasDerivAt` on `t ≥ 0`, as in `IsSelfSimilarODE`.
The source states the unique maximum without proof.

Source: H. Berestycki, B. Desjardins, J. S. Weitz and J.-M. Oury, "Epidemic modeling with
heterogeneity and social diffusion", Journal of Mathematical Biology 86 (2023), article 60,
section 5.1, Propositions 1–5, https://doi.org/10.1007/s00285-022-01861-w. -/
public theorem_wanted reduced_heterogeneous_sir_long_time
    {β₀ β₁ γ μ₀ D : ℝ} {S lam I R : ℝ → ℝ}
    (_hβ₀ : 0 ≤ β₀) (hβ₁ : 0 < β₁) (hγ : 0 < γ) (_hμ₀ : 0 ≤ μ₀) (_hD : 0 ≤ D)
    (hlam : ∀ t, 0 ≤ t → 0 < lam t)
    (hS0 : 0 < S 0) (hI0 : 0 < I 0) (hR0 : R 0 = 0) (hSI : S 0 + I 0 = 1)
    (_hmean0 : β₀ ≤ meanTransmission β₀ β₁ lam 0)
    (h : IsSelfSimilarODE β₀ β₁ γ 1 (fun _ => μ₀) (fun _ => D) S lam I R) :
    (∀ t, 0 ≤ t → β₀ ≤ meanTransmission β₀ β₁ lam t) ∧
    ∃ Sinf Rinf : ℝ,
      Tendsto S atTop (𝓝 Sinf) ∧ Tendsto I atTop (𝓝 0) ∧ Tendsto R atTop (𝓝 Rinf) ∧
      Sinf ∈ Set.Ico (0 : ℝ) 1 ∧ Rinf ∈ Set.Ioc (0 : ℝ) 1 ∧ Sinf + Rinf = 1 ∧
      (0 < μ₀ →
        (∃ M : ℝ, ∀ t, 0 ≤ t → meanTransmission β₀ β₁ lam t ≤ M) ∧
        Tendsto (meanTransmission β₀ β₁ lam) atTop (𝓝 (β₀ + D * β₁ / μ₀)) ∧
        (β₀ + D * β₁ / μ₀) * Sinf ≤ γ) ∧
      (μ₀ = 0 → 0 < D →
        Tendsto (meanTransmission β₀ β₁ lam) atTop atTop ∧ Sinf = 0 ∧ Rinf = 1) ∧
      (0 < μ₀ → D = 0 →
        AntitoneOn (meanTransmission β₀ β₁ lam) (Set.Ici 0) ∧
        Tendsto (meanTransmission β₀ β₁ lam) atTop (𝓝 β₀) ∧
        (γ < meanTransmission β₀ β₁ lam 0 * S 0 →
          ∃! t : ℝ, 0 ≤ t ∧ IsMaxOn I (Set.Ici 0) t) ∧
        ∀ (Sa Ia Ra Sb Ib Rb : ℝ → ℝ) (Ta Tb : ℝ),
          MathlibExt.Biology.Epidemiology.SIR.IsSolution (meanTransmission β₀ β₁ lam 0) γ 1
            Sa Ia Ra →
          Sa 0 = S 0 → Ia 0 = I 0 → Ra 0 = 0 → Tendsto Sa atTop (𝓝 Ta) →
          MathlibExt.Biology.Epidemiology.SIR.IsSolution β₀ γ 1 Sb Ib Rb →
          Sb 0 = S 0 → Ib 0 = I 0 → Rb 0 = 0 → Tendsto Sb atTop (𝓝 Tb) →
          Ta ≤ Sinf ∧ Sinf ≤ Tb)

end WantedExt.Biology.HeterogeneousSIRSelfSimilarWanted
