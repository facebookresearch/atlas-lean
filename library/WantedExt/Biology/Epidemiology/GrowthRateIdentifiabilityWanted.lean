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
public import Mathlib.Order.Interval.Set.Defs

/-!
# Growth-rate identifiability in the exponential phase

Early case counts see an SIR-type model only through an exponential mean curve. The exact curve
with a positive amplitude identifies its amplitude and its growth rate, but not the reporting
fraction nor, when the growth rate is nonzero, the basic reproduction number; with amplitude zero
the curve is the same at every growth rate. `growth_rate_identifiability` collects that
nonidentifiability for the model with confirmed cases of Roda, Varughese, Han and Li and for the
pure SIR model whose early phase Dehning, Zierenberg, Spitzner, Wibral, Neto, Wilczek and Priesemann
scan.
-/

@[expose] public section

open MathlibExt.Biology.Epidemiology

namespace WantedExt.Biology.Epidemiology.GrowthRateIdentifiabilityWanted

/-- **Nonidentifiability of early epidemic growth.** Fix a population size `N > 0`. In the
SIR-type model whose confirmed cases are a fraction of the infections,

`S' = -β I S`, `I' = β I S - (ρ + μ) I`, `R' = ρ I - d R`,

with transmission rate `β` per contact pair, diagnosis (case-reporting) rate `ρ`, recovery rate
`μ` and the source's rate `d` in the removed equation, the newly confirmed cases at time `t`
have mean `ρ I t`. In the initial phase `S t ≈ S 0 ≈ N`, so the infective equation linearizes
to `I' = (β N - ρ - μ) I` and the mean case curve becomes
`meanCases β ρ μ I₀ t = ρ I₀ exp ((β N - ρ - μ) t)`, the `let` of the statement. Then, with
`lam` written for the transmission rate `λ` of the pure SIR model:

1. along any solution of the three equations above with `S 0 = N` (all three equations are
   hypotheses, as the source's system is what is being linearized; only the second and
   `S 0 = N` are used), the initial growth is `I' 0 = (β N - ρ - μ) I 0`;
2. `t ↦ I₀ exp ((β N - ρ - μ) t)` solves that linearized equation everywhere;
3. for positive diagnosis rates and positive initial infectives, two early mean case curves are
   equal if and only if the growth rates `β N - ρ - μ` and the amplitudes `ρ I₀` agree: the
   curve sees the parameters only through the pair `(r, A)`;
4. hence, for every growth rate `r`, amplitude `A`, recovery rate `μ` and diagnosis rate
   `ρ > 0`, the parameters `β = (r + ρ + μ) / N` and `I₀ = A / ρ` give the mean case curve
   `t ↦ A exp (r t)`, which does not depend on `ρ`;
5. so every real functional `L` of the early mean case curve -- in particular a Gaussian,
   Poisson or negative binomial likelihood of early case counts with mean `ρ I t`, its other
   parameters (such as a variance or a dispersion) held fixed, which then depends on the
   parameters only through that curve -- takes the same value at all members of
   that family; this conjunct restates conjunct 4 and carries no further content;
6. for a fixed recovery rate `μ > 0` the basic reproduction number `β N / (ρ + μ)` does differ
   between two members of the family with distinct positive diagnosis rates whenever `r ≠ 0`, so
   early case counts do not identify it;
7. for the pure SIR model `S' = -lam S I / N`, `I' = lam S I / N - γ I`, `R' = γ I`
   (`MathlibExt.Biology.Epidemiology.SIR.IsSolution lam γ N S I R`), every solution with a
   fully susceptible population `S 0 = N` has initial growth `I' 0 = (lam - γ) I 0`;
8. that model is observed through its reported new infections `lam S I / N`, which in the
   exponential phase, where `S ≈ N` and `I t = I₀ exp ((lam - γ) t)`, is the curve
   `t ↦ lam I₀ exp ((lam - γ) t)`. For positive transmission rates and positive initial
   infectives, two such curves are equal if and only if the effective growth rates `lam - γ`
   and the amplitudes `lam I₀` agree: only `lam - γ` and an amplitude are identified, and the
   initial number of infectives is not;
9. so for two parameter pairs with positive transmission rates on a line of constant `lam - γ`
   in the `(lam, γ)` plane, a real functional `L` of that curve takes exactly the same set of
   values as the initial number of infectives ranges over the positive reals. Hence every value
   a likelihood of early counts attains at one point of such a line it attains at every point
   of the line, with the amplitude chosen there: if a maximum is attained, it is also attained at
   every admissible point on the same growth line after rescaling the initial value. Equal ranges
   do not say that a maximum exists;
10. along that line the reproduction number `lam / γ` differs between distinct positive recovery
    rates whenever `lam - γ ≠ 0`.

The claims the sources make beyond these -- that the reproduction number is identified only
through prior information on the removal rates or on the reporting fraction, that the members
of the family separate once susceptibles are depleted, and that a flat likelihood makes
nonlinear least squares and random-walk samplers converge poorly -- are not stated here.

Sources: W. C. Roda, M. B. Varughese, D. Han and M. Y. Li, "Why is it difficult to accurately
predict the COVID-19 epidemic?", Infectious Disease Modelling (2020), Eqs. (2)-(3) and the
section on nonidentifiability between transmission rate and diagnosis rate,
https://doi.org/10.1016/j.idm.2020.03.001; J. Dehning, J. Zierenberg, F. P. Spitzner,
M. Wibral, J. P. Neto, M. Wilczek and V. Priesemann, "Inferring change points in the spread of
COVID-19 reveals the effectiveness of interventions", Science 369 (2020), eabb9789, Eq. (2) and
Fig. 1I, https://doi.org/10.1126/science.abb9789. -/
theorem_wanted growth_rate_identifiability (N : ℝ) (hN : 0 < N) :
    let meanCases : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
      fun β ρ μ I₀ t => ρ * I₀ * Real.exp ((β * N - ρ - μ) * t)
    (∀ (β ρ μ d : ℝ) (S I R : ℝ → ℝ),
        (∀ t, 0 ≤ t → HasDerivAt S (-(β * I t * S t)) t) →
        (∀ t, 0 ≤ t → HasDerivAt I (β * I t * S t - (ρ + μ) * I t) t) →
        (∀ t, 0 ≤ t → HasDerivAt R (ρ * I t - d * R t) t) →
        S 0 = N → HasDerivAt I ((β * N - ρ - μ) * I 0) 0) ∧
      (∀ β ρ μ I₀ t : ℝ,
        HasDerivAt (fun s : ℝ => I₀ * Real.exp ((β * N - ρ - μ) * s))
          ((β * N - ρ - μ) * (I₀ * Real.exp ((β * N - ρ - μ) * t))) t) ∧
      (∀ β₁ ρ₁ μ₁ I₁ β₂ ρ₂ μ₂ I₂ : ℝ, 0 < ρ₁ → 0 < I₁ → 0 < ρ₂ → 0 < I₂ →
        (meanCases β₁ ρ₁ μ₁ I₁ = meanCases β₂ ρ₂ μ₂ I₂ ↔
          β₁ * N - ρ₁ - μ₁ = β₂ * N - ρ₂ - μ₂ ∧ ρ₁ * I₁ = ρ₂ * I₂)) ∧
      (∀ r A μ ρ : ℝ, 0 < ρ →
        meanCases ((r + ρ + μ) / N) ρ μ (A / ρ) = fun t => A * Real.exp (r * t)) ∧
      (∀ (L : (ℝ → ℝ) → ℝ) (r A μ ρ₁ ρ₂ : ℝ), 0 < ρ₁ → 0 < ρ₂ →
        L (meanCases ((r + ρ₁ + μ) / N) ρ₁ μ (A / ρ₁)) =
          L (meanCases ((r + ρ₂ + μ) / N) ρ₂ μ (A / ρ₂))) ∧
      (∀ r μ ρ₁ ρ₂ : ℝ, r ≠ 0 → 0 < μ → 0 < ρ₁ → 0 < ρ₂ → ρ₁ ≠ ρ₂ →
        (r + ρ₁ + μ) / N * N / (ρ₁ + μ) ≠ (r + ρ₂ + μ) / N * N / (ρ₂ + μ)) ∧
      (∀ (lam γ : ℝ) (S I R : ℝ → ℝ), SIR.IsSolution lam γ N S I R → S 0 = N →
        HasDerivAt I ((lam - γ) * I 0) 0) ∧
      (∀ lam₁ γ₁ lam₂ γ₂ I₁ I₂ : ℝ, 0 < lam₁ → 0 < I₁ → 0 < lam₂ → 0 < I₂ →
        ((fun t : ℝ => lam₁ * I₁ * Real.exp ((lam₁ - γ₁) * t)) =
            (fun t : ℝ => lam₂ * I₂ * Real.exp ((lam₂ - γ₂) * t)) ↔
          lam₁ - γ₁ = lam₂ - γ₂ ∧ lam₁ * I₁ = lam₂ * I₂)) ∧
      (∀ (L : (ℝ → ℝ) → ℝ) (lam₁ γ₁ lam₂ γ₂ : ℝ), 0 < lam₁ → 0 < lam₂ →
        lam₁ - γ₁ = lam₂ - γ₂ →
        Set.range (fun I₀ : Set.Ioi (0 : ℝ) =>
            L (fun t : ℝ => lam₁ * (I₀ : ℝ) * Real.exp ((lam₁ - γ₁) * t))) =
          Set.range (fun I₀ : Set.Ioi (0 : ℝ) =>
            L (fun t : ℝ => lam₂ * (I₀ : ℝ) * Real.exp ((lam₂ - γ₂) * t)))) ∧
      (∀ lam₁ γ₁ γ₂ : ℝ, lam₁ - γ₁ ≠ 0 → 0 < γ₁ → 0 < γ₂ → γ₁ ≠ γ₂ →
        lam₁ / γ₁ ≠ (lam₁ - γ₁ + γ₂) / γ₂)

end WantedExt.Biology.Epidemiology.GrowthRateIdentifiabilityWanted
