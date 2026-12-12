/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import MathlibExt.Probability.Distributions.GammaLIntegral
public import MathlibExt.Probability.Distributions.GammaMoments

/-!
# Gamma–Gompertz–Makeham frailty hazard

The cohort hazard obtained by averaging individual hazards over surviving frailties.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace WantedExt.Biology.GammaGompertzMakehamWanted

/-- The hazard $\mu(x, z) = z a e^{b x} + c$ of an individual with lifetime-fixed frailty $z$ at
age $x$: the frailty multiplies the Gompertz term $a e^{b x}$, and $c$ is the age-independent
Makeham term. The definition takes all real $a$, $b$, $c$, $x$ and $z$; the source uses it for
ages $x \ge 0$ and gamma-distributed frailty $z > 0$.

Source: N. Hartemink, T. I. Missov and H. Caswell, "Stochasticity, heterogeneity, and variance
in longevity in human populations", Theoretical Population Biology 114 (2017), 107–116, §2
(Eq. 2), https://doi.org/10.1016/j.tpb.2017.01.001. -/
noncomputable def individualHazard (a b c x z : ℝ) : ℝ :=
  z * a * Real.exp (b * x) + c

/-- Individual survival from age zero, the exponential of minus cumulative hazard. -/
noncomputable def individualSurvival (a b c x z : ℝ) : ℝ :=
  Real.exp (-(z * (a / b * (Real.exp (b * x) - 1)) + c * x))

/-- Mean-one gamma frailty with variance `γ > 0`, using shape and rate `1 / γ`.
At `γ = 0`, all individuals have frailty one. -/
noncomputable def frailtyMeasure (γ : ℝ) : Measure ℝ :=
  if γ = 0 then Measure.dirac 1 else gammaMeasure (1 / γ) (1 / γ)

/-- Cohort survival, averaging the individual survival probabilities at age `x`. -/
noncomputable def cohortSurvival (a b c γ x : ℝ) : ℝ :=
  ∫ z, individualSurvival a b c x z ∂frailtyMeasure γ

/-- Cohort hazard, averaging individual hazards with survival weights. -/
noncomputable def marginalHazard (a b c γ x : ℝ) : ℝ :=
  (∫ z, individualHazard a b c x z * individualSurvival a b c x z ∂frailtyMeasure γ) /
    cohortSurvival a b c γ x

/-- **Gamma–Gompertz–Makeham marginal hazard.** For `a, b > 0`, `c ≥ 0` and `γ ≥ 0`,
mean-one frailty has variance `γ`. In shape–rate notation, gamma frailty has mean `κ / λ`
and variance `κ / λ²`; mean one forces `λ = κ` and variance `1 / λ`.
Survival-weighted averaging gives
`a exp(b x) / (1 + (a γ / b) (exp(b x) - 1)) + c`, starting at `a + c`.
For `γ > 0`, its derivative has the sign of `b - a γ`: it increases, is constant,
or decreases according as `b > a γ`, `b = a γ`, or `b < a γ`, and tends to `b / γ + c`.
For `γ = 0`, the homogeneous Gompertz–Makeham hazard tends to infinity.

The integral formulation records integrability and positive cohort survival as conclusions;
age-dependent claims are restricted to `x ≥ 0`. The gamma survival transform is the instance
of `ProbabilityTheory.lintegral_gammaPDF_mul_exp` at `a / b * (exp(b x) - 1)`.

Source: N. Hartemink, T. I. Missov and H. Caswell, "Stochasticity, heterogeneity, and variance
in longevity in human populations", Theoretical Population Biology 114 (2017), 107–116,
§2 (Eqs. 1–3) and §3 (Eqs. 4–5), https://doi.org/10.1016/j.tpb.2017.01.001. -/
theorem_wanted gammaGompertzMakeham_marginalHazard (a b c γ : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (hγ : 0 ≤ γ) :
    (∀ (κ lam : ℝ), 0 < κ → 0 < lam →
      (∫ z, z ∂gammaMeasure κ lam) = κ / lam ∧
      variance id (gammaMeasure κ lam) = κ / lam ^ 2 ∧
      ((∫ z, z ∂gammaMeasure κ lam) = 1 →
        lam = κ ∧ variance id (gammaMeasure κ lam) = 1 / lam)) ∧
    IsProbabilityMeasure (frailtyMeasure γ) ∧
    (∀ᵐ z ∂frailtyMeasure γ, 0 < z) ∧
    (∫ z, z ∂frailtyMeasure γ) = 1 ∧
    variance id (frailtyMeasure γ) = γ ∧
    (∀ (x : ℝ), 0 ≤ x →
      Integrable (individualSurvival a b c x) (frailtyMeasure γ) ∧
      Integrable (fun z => individualHazard a b c x z * individualSurvival a b c x z)
        (frailtyMeasure γ) ∧
      0 < cohortSurvival a b c γ x ∧
      marginalHazard a b c γ x =
        a * Real.exp (b * x) / (1 + (a * γ / b) * (Real.exp (b * x) - 1)) + c) ∧
    marginalHazard a b c γ 0 = a + c ∧
    (0 < γ →
      (∀ (x : ℝ), 0 ≤ x →
        cohortSurvival a b c γ x =
          Real.exp (-(c * x)) *
            (1 + (a * γ / b) * (Real.exp (b * x) - 1)) ^ (-(1 / γ))) ∧
      (∀ (x : ℝ), 0 ≤ x →
        HasDerivAt (marginalHazard a b c γ)
          (a * Real.exp (b * x) * (b - a * γ) /
            (1 + (a * γ / b) * (Real.exp (b * x) - 1)) ^ 2) x ∧
        (0 < deriv (marginalHazard a b c γ) x ↔ a * γ < b) ∧
        (deriv (marginalHazard a b c γ) x = 0 ↔ b = a * γ) ∧
        (deriv (marginalHazard a b c γ) x < 0 ↔ b < a * γ)) ∧
      Tendsto (marginalHazard a b c γ) atTop (𝓝 (b / γ + c)) ∧
      (a * γ < b → StrictMonoOn (marginalHazard a b c γ) (Ici 0)) ∧
      (b = a * γ → ∀ (x : ℝ), 0 ≤ x → marginalHazard a b c γ x = a + c) ∧
      (b < a * γ → StrictAntiOn (marginalHazard a b c γ) (Ici 0))) ∧
    (γ = 0 →
      (∀ (x : ℝ), 0 ≤ x → marginalHazard a b c γ x = a * Real.exp (b * x) + c) ∧
      Tendsto (marginalHazard a b c γ) atTop atTop)

end WantedExt.Biology.GammaGompertzMakehamWanted
