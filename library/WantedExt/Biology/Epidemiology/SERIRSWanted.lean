/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.AwarenessSISThreshold
public import Domains.Biology.Epidemiology.NextGenerationMatrix

/-! # Reproduction-number threshold for the SE(R)IRS model -/

public section

open WantedExt.Biology.Epidemiology.AwarenessSISThresholdWanted
  (LocallyAsymptoticallyStable Unstable)

namespace MathlibExt.Biology.Epidemiology.SERIRS

/-- In the closed SE(R)IRS model, the nonnegative compartments `(S, E, I, R)` sum to `n > 0`.
The rates `β, σ, δ, γ, ω` are positive and the relative infectiousness `α` lies in `[0, 1]`.
Susceptibles enter `E` at total rate `β S (I + α E) / n`. Each exposed individual moves to `I`
at rate `σ` or directly to `R` at rate `δ`; the rates from `I` to `R` and from `R` back to `S`
are `γ` and `ω`, respectively.

For the infected classes `(E, I)` at the disease-free equilibrium `(n, 0, 0, 0)`, the spectral
radius of the next-generation matrix is `R₀ = ((α γ + σ) / (δ + σ)) (β / γ)`. Below one, this
equilibrium is locally asymptotically stable and there is no endemic equilibrium. Above one,
it is unstable and there is exactly one endemic equilibrium, which is locally asymptotically
stable. Endemic means `I > 0` at equilibrium in the population simplex.

Stability is relative to the simplex. Local asymptotic stability requires forward solutions
in the simplex from all sufficiently close feasible states, Lyapunov stability and convergence
of all such sufficiently close solutions. Instability means failure of Lyapunov stability.

Source: [M. Chyba, T. Klotz, Y. Mileyko and C. Shanbrom, *A look at endemic equilibria of
compartmental epidemiological models and model control via vaccination and mitigation*
(Proposition 1 and Theorem 2, numbering of arXiv:2109.01738)
(not read; unverified)][chyba2023endemic]. -/
theorem_wanted reproductionNumber_threshold (n α β σ δ γ ω : ℝ) (hn : 0 < n)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : 0 < β) (hσ : 0 < σ) (hδ : 0 < δ) (hγ : 0 < γ)
    (hω : 0 < ω) :
    let field := fun x : Fin 4 → ℝ =>
      let incidence := β * x 0 * (x 2 + α * x 1) / n
      ![-incidence + ω * x 3, incidence - (σ + δ) * x 1,
        σ * x 1 - γ * x 2, δ * x 1 + γ * x 2 - ω * x 3]
    let D : Set (Fin 4 → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = n}
    let dfe := ![n, 0, 0, 0]
    let endemic := fun x : Fin 4 → ℝ => x ∈ D ∧ field x = 0 ∧ 0 < x 2
    let stable := fun e : Fin 4 → ℝ =>
      LocallyAsymptoticallyStable field D e ∧
        ∃ r > 0, ∀ y ∈ D, dist y e < r → ∃ x : ℝ → Fin 4 → ℝ,
          x 0 = y ∧ IsIntegralCurveOn x (fun _ => field) (Set.Ici 0) ∧ ∀ t ≥ 0, x t ∈ D
    let R₀ := NextGenerationMatrix.R0 !![α * β, β; 0, 0] !![σ + δ, 0; -σ, γ]
    R₀ = ((α * γ + σ) / (δ + σ)) * (β / γ) ∧ field dfe = 0 ∧
      (R₀ < 1 → stable dfe ∧ ¬ ∃ x, endemic x) ∧
      (1 < R₀ → Unstable field D dfe ∧ ∃ e, endemic e ∧ (∀ x, endemic x → x = e) ∧ stable e)

end MathlibExt.Biology.Epidemiology.SERIRS
