/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# An SEAIR model with reinfection structured by immunity age

Jing, Xue and Yang (2024) split a population into susceptible (`S`), latent (`E`), asymptomatic
infectious (`A`) and symptomatic infectious (`I`) individuals, and immune individuals, vaccinated
or recovered, with density `r(t, τ)` over the immunity age `τ` (the time since vaccination or
recovery). Write `N = S + E + A + I + ∫₀^∞ r(t, τ) dτ` for the total population and
`λ = (θ E + ε A + I) / N`. Their model, eq. (1) with the boundary condition (2), is

  `S' = Λ - β_s S λ - (α + u) S`,
  `E' = (β_s S + ∫₀^∞ β_r(τ) r(t, τ) dτ) λ - (σ + u) E`,
  `A' = (1 - ρ) σ E - (γ_A + u) A`,
  `I' = ρ σ E - (γ_I + μ + u) I`,
  `∂_t r + ∂_τ r = -β_r(τ) λ r - u r`,   `r(t, 0) = α S + γ_A A + γ_I I`,

with recruitment `Λ`, vaccination rate `α`, natural and disease-induced death rates `u` and `μ`,
progression rate `σ`, symptomatic proportion `ρ`, recovery rates `γ_A` and `γ_I`, relative
infectiousness `θ` and `ε` of latent and asymptomatic individuals, transmission rate `β_s` to
susceptible individuals, and reinfection rate `β_r(τ) λ` of immune individuals of immunity age
`τ`, where `β_r(τ) = β̄ β_{r0}(τ)` with `β_{r0}` increasing (immunity wanes) with values in
`(0, 1]`. The scale `β̄` of reinfection is the bifurcation parameter, written `βbar` below.

Their disease-free equilibrium is `P₀ = (Λ / (α + u), 0, 0, 0, α Λ / (α + u) e^{-u τ})`, and,
with `N₀ = S⁰ + ∫₀^∞ r⁰`, their basic reproduction number is (§1)

  `R₀ = (β_s S⁰ + ∫₀^∞ β_r(τ) r⁰(τ) dτ) K / ((σ + u) N₀)`,
  `K = θ + (1 - ρ) σ ε / (γ_A + u) + ρ σ / (γ_I + μ + u)`.

Under the source's hypotheses, `R₀ = 1` exactly at
`β̄ = β̄* = ((σ + u) (α + u) / (u K) - β_s) / (α J)`, `J = ∫₀^∞ β_{r0}(τ) e^{-u τ} dτ`
(`reproductionNumber_eq_one_iff`). The source's Theorem 1.1 says that at `R₀ = 1` the
disease-free equilibrium undergoes a transcritical bifurcation, backward if the coefficient `a` of
eq. (3), with its misprint corrected (`bifurcationCoefficient`), is positive and forward if it is
negative.

## Conventions

A state's immune density `r` is a function on `ℝ`; only its values on `[0, ∞)` enter the model.
An equilibrium solves the stationary equations: the right-hand sides above vanish, and `r` is an
integrable solution of `∂_τ r = -(β̄ β_{r0}(τ) λ + u) r` with `r(0) = α S + γ_A A + γ_I I`,
written in integral form. The distance between states is that of `ℝ⁴ × L¹(0, ∞)`, the source's
state space, with values in `[0, ∞]` and Mathlib's `L¹` seminorm `eLpNorm · 1` on `(0, ∞)` for
the densities. With Lean's `x / 0 = 0`, `λ = 0` for a state with `N = 0`. Each result states
the hypotheses its proof needs, mostly the source's standing hypotheses `Params.Admissible`.

## Main definitions

* `Params`, `Params.Admissible`: the parameters and the source's hypotheses on them.
* `State`, `State.total`, `State.l1Dist`, `State.Nonneg`: states, their total population, the
  distance of `ℝ⁴ × L¹(0, ∞)`, with values in `[0, ∞]`, and nonnegativity.
* `infectiousFraction`, `IsEquilibrium`: the weighted infectious fraction `λ` and the equilibria.
* `diseaseFreeEquilibrium`, `infectivity`, `reinfectionIntegral`, `reproductionNumber`,
  `criticalBeta`: `P₀`, `K`, `J`, `R₀` and `β̄*`.
* `bifurcationCoefficient`: the coefficient `a` of eq. (3), with its misprint corrected.
* `HasTranscriticalBifurcation`: a transcritical bifurcation from `P₀` at `β̄ = β̄*`, along a
  branch of equilibria parametrized by `E`, with a given slope of `β̄` against `E`.

## Main results

* `State.l1Dist_eq_ofReal`, `State.l1Dist_eq_top_iff`: for densities integrable on `(0, ∞)` the
  distance is `|S - S'| + |E - E'| + |A - A'| + |I - I'| + ∫₀^∞ |r - r'|`, and it is `∞` exactly
  when `r - r'` is not integrable on `(0, ∞)`.
* `isEquilibrium_diseaseFreeEquilibrium`: `P₀` is an equilibrium for every `β̄`.
* `diseaseFreeEquilibrium_total`: `N₀ = Λ / u`.
* `reproductionNumber_eq`, `reproductionNumber_eq_one_add`: `R₀ = u K (β_s + α β̄ J) / ((σ + u)
  (α + u))`, an increasing affine function of `β̄` equal to `1` at `β̄*`.
* `reproductionNumber_criticalBeta`, `reproductionNumber_lt_one_iff`,
  `reproductionNumber_eq_one_iff`, `one_lt_reproductionNumber_iff`: `R₀ = 1` exactly at `β̄*`,
  `R₀ < 1` below and `R₀ > 1` above.
* `HasTranscriticalBifurcation.backward`, `HasTranscriticalBifurcation.forward`: a negative slope
  gives endemic equilibria arbitrarily close to `P₀` with `R₀ < 1`, and only with `R₀ < 1` close
  to `(β̄*, P₀)`; a positive slope, the same with `R₀ > 1`.

## References

* S. Jing, L. Xue and J. Yang, *Backward bifurcation arising from decline of immunity against
  emerging infectious diseases*, Applied Mathematics Letters 158 (2024), 109241,
  <https://doi.org/10.1016/j.aml.2024.109241>; preprint arXiv:2406.01957, eq. (1)–(3),
  Theorem 1.1 and §2. Locators follow the preprint.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.ImmunityAgeReinfection

open MeasureTheory Set Filter Real
open scoped Topology ENNReal

/-- **Immunity-age reinfection model: parameters.** The parameters of the model of Jing, Xue and
Yang (2024), eq. (1)–(2), with no sign conditions (`Params.Admissible` gives the source's). The
transmission rate to immune individuals of immunity age `τ` is `β_r(τ) = β̄ β_{r0}(τ)`; its scale
`β̄`, the bifurcation parameter, is not a field.

Source: S. Jing, L. Xue and J. Yang, *Backward bifurcation arising from decline of immunity
against emerging infectious diseases*, Applied Mathematics Letters 158 (2024), 109241 (preprint
arXiv:2406.01957), eq. (1)–(2) and §1. -/
structure Params where
  /-- Recruitment rate `Λ` of susceptible individuals. -/
  Λ : ℝ
  /-- Vaccination rate `α` of susceptible individuals. -/
  α : ℝ
  /-- Natural death rate `u`. -/
  u : ℝ
  /-- Disease-induced death rate `μ` of symptomatic individuals. -/
  μ : ℝ
  /-- Rate `σ` at which latent individuals become infectious. -/
  σ : ℝ
  /-- Recovery rate `γ_A` of asymptomatic individuals. -/
  γA : ℝ
  /-- Recovery rate `γ_I` of symptomatic individuals. -/
  γI : ℝ
  /-- Proportion `ρ` of latent individuals who become symptomatic. -/
  ρ : ℝ
  /-- Relative infectiousness `θ` of latent individuals. -/
  θ : ℝ
  /-- Relative infectiousness `ε` of asymptomatic individuals. -/
  ε : ℝ
  /-- Transmission rate `β_s` from latent and infectious to susceptible individuals. -/
  βs : ℝ
  /-- Profile `β_{r0}` over immunity age of the transmission rate to immune individuals; only its
  values on `[0, ∞)` matter. -/
  βr0 : ℝ → ℝ

/-- **Immunity-age reinfection model: admissible parameters.** The source's standing hypotheses
on the parameters: `Λ, α, u, μ, σ, γ_A, γ_I, β_s > 0`, `θ, ε ∈ (0, 1]`, a profile `β_{r0}` with
values in `(0, 1]` on `[0, ∞)` that is increasing there, and `0 < ρ ≤ 1`, as the source's
`ρ > 0` is a proportion.

Source: S. Jing, L. Xue and J. Yang, *Backward bifurcation arising from decline of immunity
against emerging infectious diseases*, Applied Mathematics Letters 158 (2024), 109241 (preprint
arXiv:2406.01957), §1. -/
structure Params.Admissible (p : Params) : Prop where
  Λ_pos : 0 < p.Λ
  α_pos : 0 < p.α
  u_pos : 0 < p.u
  μ_pos : 0 < p.μ
  σ_pos : 0 < p.σ
  γA_pos : 0 < p.γA
  γI_pos : 0 < p.γI
  ρ_pos : 0 < p.ρ
  ρ_le_one : p.ρ ≤ 1
  θ_pos : 0 < p.θ
  θ_le_one : p.θ ≤ 1
  ε_pos : 0 < p.ε
  ε_le_one : p.ε ≤ 1
  βs_pos : 0 < p.βs
  βr0_pos : ∀ τ, 0 ≤ τ → 0 < p.βr0 τ
  βr0_le_one : ∀ τ, 0 ≤ τ → p.βr0 τ ≤ 1
  βr0_monotoneOn : MonotoneOn p.βr0 (Ici 0)

/-- **Immunity-age reinfection model: states.** A state `(S, E, A, I, r)` of the model: the
numbers of susceptible, latent, asymptomatic and symptomatic individuals, and the density `r` of
immune individuals over immunity age, of which only the values on `[0, ∞)` matter.

Source: S. Jing, L. Xue and J. Yang, *Backward bifurcation arising from decline of immunity
against emerging infectious diseases*, Applied Mathematics Letters 158 (2024), 109241 (preprint
arXiv:2406.01957), eq. (1). -/
structure State where
  /-- Susceptible individuals `S`. -/
  S : ℝ
  /-- Latent individuals `E`. -/
  E : ℝ
  /-- Asymptomatic infectious individuals `A`. -/
  A : ℝ
  /-- Symptomatic infectious individuals `I`. -/
  I : ℝ
  /-- Density `r(τ)` of immune individuals at immunity age `τ ≥ 0`. -/
  r : ℝ → ℝ

namespace State

/-- **Immunity-age reinfection model: total population.** The total population
`N = S + E + A + I + ∫₀^∞ r(τ) dτ` of a state (with Lean's convention that the integral of a
non-integrable density is `0`).

Source: S. Jing, L. Xue and J. Yang, *Backward bifurcation arising from decline of immunity
against emerging infectious diseases*, Applied Mathematics Letters 158 (2024), 109241 (preprint
arXiv:2406.01957), §1, after eq. (2). -/
noncomputable def total (x : State) : ℝ :=
  x.S + x.E + x.A + x.I + ∫ τ in Ioi 0, x.r τ

/-- **Immunity-age reinfection model: distance between states.** The distance
`|S - S'| + |E - E'| + |A - A'| + |I - I'| + ‖r - r'‖` of two states, with values in `[0, ∞]`,
where `‖r - r'‖ = eLpNorm (r - r') 1` is Mathlib's `L¹` seminorm, on `(0, ∞)`, of the difference
of their densities: the distance of the source's state space `ℝ⁴ × L¹(0, ∞)`.

Source: S. Jing, L. Xue and J. Yang, *Backward bifurcation arising from decline of immunity
against emerging infectious diseases*, Applied Mathematics Letters 158 (2024), 109241 (preprint
arXiv:2406.01957), §2. -/
noncomputable def l1Dist (x y : State) : ℝ≥0∞ :=
  ENNReal.ofReal (|x.S - y.S| + |x.E - y.E| + |x.A - y.A| + |x.I - y.I|) +
    eLpNorm (x.r - y.r) 1 (volume.restrict (Ioi 0))

/-- **Immunity-age reinfection model: nonnegative states.** A state is nonnegative:
`S, E, A, I ≥ 0` and `r(τ) ≥ 0` for every `τ ≥ 0`.

Source: S. Jing, L. Xue and J. Yang, *Backward bifurcation arising from decline of immunity
against emerging infectious diseases*, Applied Mathematics Letters 158 (2024), 109241 (preprint
arXiv:2406.01957), §1. -/
def Nonneg (x : State) : Prop :=
  0 ≤ x.S ∧ 0 ≤ x.E ∧ 0 ≤ x.A ∧ 0 ≤ x.I ∧ ∀ τ, 0 ≤ τ → 0 ≤ x.r τ

-- For densities integrable on `(0, ∞)`, the distance is
-- `|S - S'| + |E - E'| + |A - A'| + |I - I'| + ∫₀^∞ |r(τ) - r'(τ)| dτ`.
theorem l1Dist_eq_ofReal {x y : State} (hx : IntegrableOn x.r (Ioi 0))
    (hy : IntegrableOn y.r (Ioi 0)) :
    x.l1Dist y = ENNReal.ofReal (|x.S - y.S| + |x.E - y.E| + |x.A - y.A| + |x.I - y.I| +
      ∫ τ in Ioi 0, |x.r τ - y.r τ|) := by
  have hint : Integrable (x.r - y.r) (volume.restrict (Ioi 0)) := hx.sub hy
  rw [l1Dist, eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hint,
    ← ENNReal.ofReal_add (by positivity) (integral_nonneg fun _ => norm_nonneg _)]
  simp [Real.norm_eq_abs]

-- The distance is `∞` exactly when the densities differ by a function not integrable on `(0, ∞)`.
theorem l1Dist_eq_top_iff {x y : State} :
    x.l1Dist y = ⊤ ↔ ¬ IntegrableOn (x.r - y.r) (Ioi 0) := by
  rw [l1Dist, ENNReal.add_eq_top, IntegrableOn, ← memLp_one_iff_integrable,
    memLp_iff_eLpNorm_of_ne_zero one_ne_zero, lt_top_iff_ne_top]
  simp

-- The latent coordinate is controlled by the distance.
theorem abs_E_sub_le_l1Dist (x y : State) : ENNReal.ofReal |x.E - y.E| ≤ x.l1Dist y := by
  unfold l1Dist
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) le_self_add
  linarith [abs_nonneg (x.S - y.S), abs_nonneg (x.A - y.A), abs_nonneg (x.I - y.I)]

end State

namespace Params

variable (p : Params)

/-- **Immunity-age reinfection model: weighted infectious fraction.** The weighted infectious
fraction `λ = (θ E + ε A + I) / N` of a state, `N` its total population (with Lean's convention
`x / 0 = 0` when `N = 0`). In the model, susceptible individuals are infected at rate `β_s λ`, and
immune individuals of immunity age `τ` at rate `β̄ β_{r0}(τ) λ`.

Source: S. Jing, L. Xue and J. Yang, *Backward bifurcation arising from decline of immunity
against emerging infectious diseases*, Applied Mathematics Letters 158 (2024), 109241 (preprint
arXiv:2406.01957), eq. (1). -/
noncomputable def infectiousFraction (x : State) : ℝ :=
  (p.θ * x.E + p.ε * x.A + x.I) / x.total

/-- **Immunity-age reinfection model: equilibria.** `x` is an equilibrium (a stationary
solution) of the model of Jing, Xue and Yang (2024), eq. (1)–(2), with reinfection scale `βbar`
(the source's `β̄`), for `λ = p.infectiousFraction x`:
the right-hand sides of the equations for `S`, `E`, `A` and `I` vanish,
`Λ - β_s S λ - (α + u) S = 0`, `(β_s S + ∫₀^∞ β̄ β_{r0}(τ) r(τ) dτ) λ - (σ + u) E = 0`,
`(1 - ρ) σ E - (γ_A + u) A = 0` and `ρ σ E - (γ_I + μ + u) I = 0`; the densities `r` and
`β_{r0} r` are integrable on `(0, ∞)`; and `r` solves the stationary immunity-age equation
`∂_τ r = -(β̄ β_{r0}(τ) λ + u) r` with boundary value `r(0) = α S + γ_A A + γ_I I`, in integral
form: `r(τ) = α S + γ_A A + γ_I I - ∫₀^τ (β̄ β_{r0}(h) λ + u) r(h) dh` for every `τ ≥ 0`. No sign
condition is imposed on `x`.

Source: S. Jing, L. Xue and J. Yang, *Backward bifurcation arising from decline of immunity
against emerging infectious diseases*, Applied Mathematics Letters 158 (2024), 109241 (preprint
arXiv:2406.01957), eq. (1)–(2) and §2. -/
structure IsEquilibrium (βbar : ℝ) (x : State) : Prop where
  integrableOn_r : IntegrableOn x.r (Ioi 0)
  integrableOn_mul_r : IntegrableOn (fun τ => p.βr0 τ * x.r τ) (Ioi 0)
  susceptible : p.Λ - p.βs * x.S * p.infectiousFraction x - (p.α + p.u) * x.S = 0
  latent : (p.βs * x.S + ∫ τ in Ioi 0, βbar * p.βr0 τ * x.r τ) * p.infectiousFraction x -
    (p.σ + p.u) * x.E = 0
  asymptomatic : (1 - p.ρ) * p.σ * x.E - (p.γA + p.u) * x.A = 0
  symptomatic : p.ρ * p.σ * x.E - (p.γI + p.μ + p.u) * x.I = 0
  immune : ∀ τ, 0 ≤ τ → x.r τ = p.α * x.S + p.γA * x.A + p.γI * x.I -
    ∫ h in (0 : ℝ)..τ, (βbar * p.βr0 h * p.infectiousFraction x + p.u) * x.r h

/-- **Immunity-age reinfection model: disease-free equilibrium.** The disease-free state
`P₀ = (S⁰, 0, 0, 0, r⁰)` with `S⁰ = Λ / (α + u)` and `r⁰(τ) = α Λ / (α + u) e^{-u τ}`, which the
source calls the disease-free equilibrium.

Source: S. Jing, L. Xue and J. Yang, *Backward bifurcation arising from decline of immunity
against emerging infectious diseases*, Applied Mathematics Letters 158 (2024), 109241 (preprint
arXiv:2406.01957), §1. -/
noncomputable def diseaseFreeEquilibrium : State where
  S := p.Λ / (p.α + p.u)
  E := 0
  A := 0
  I := 0
  r τ := p.α * p.Λ / (p.α + p.u) * exp (-p.u * τ)

/-- **Immunity-age reinfection model: infectivity factor.** The factor
`K = θ + (1 - ρ) σ ε / (γ_A + u) + ρ σ / (γ_I + μ + u)` of the basic reproduction number.

Source: S. Jing, L. Xue and J. Yang, *Backward bifurcation arising from decline of immunity
against emerging infectious diseases*, Applied Mathematics Letters 158 (2024), 109241 (preprint
arXiv:2406.01957), §1. -/
noncomputable def infectivity : ℝ :=
  p.θ + (1 - p.ρ) * p.σ * p.ε / (p.γA + p.u) + p.ρ * p.σ / (p.γI + p.μ + p.u)

/-- **Immunity-age reinfection model: survival-weighted reinfection profile.**
`J = ∫₀^∞ β_{r0}(τ) e^{-u τ} dτ`, the reinfection profile weighted by survival.

Source: S. Jing, L. Xue and J. Yang, *Backward bifurcation arising from decline of immunity
against emerging infectious diseases*, Applied Mathematics Letters 158 (2024), 109241 (preprint
arXiv:2406.01957), eq. (3). -/
noncomputable def reinfectionIntegral : ℝ :=
  ∫ τ in Ioi 0, p.βr0 τ * exp (-p.u * τ)

/-- **Immunity-age reinfection model: basic reproduction number.** The source's basic
reproduction number at reinfection scale `βbar`,
`R₀ = (β_s S⁰ + ∫₀^∞ β̄ β_{r0}(τ) r⁰(τ) dτ) K / ((σ + u) N₀)`, where `(S⁰, 0, 0, 0, r⁰)` is the
`diseaseFreeEquilibrium`, `N₀ = S⁰ + ∫₀^∞ r⁰` its total population and `K` the `infectivity`.

Source: S. Jing, L. Xue and J. Yang, *Backward bifurcation arising from decline of immunity
against emerging infectious diseases*, Applied Mathematics Letters 158 (2024), 109241 (preprint
arXiv:2406.01957), §1. -/
noncomputable def reproductionNumber (βbar : ℝ) : ℝ :=
  (p.βs * p.diseaseFreeEquilibrium.S +
      ∫ τ in Ioi 0, βbar * p.βr0 τ * p.diseaseFreeEquilibrium.r τ) * p.infectivity /
    ((p.σ + p.u) * p.diseaseFreeEquilibrium.total)

/-- **Immunity-age reinfection model: critical reinfection scale.** The critical reinfection
scale `β̄* = ((σ + u) (α + u) / (u K) - β_s) / (α J)`, with `K` the `infectivity` and `J` the
`reinfectionIntegral`.

Source: S. Jing, L. Xue and J. Yang, *Backward bifurcation arising from decline of immunity
against emerging infectious diseases*, Applied Mathematics Letters 158 (2024), 109241 (preprint
arXiv:2406.01957), §1. -/
noncomputable def criticalBeta : ℝ :=
  ((p.σ + p.u) * (p.α + p.u) / (p.u * p.infectivity) - p.βs) / (p.α * p.reinfectionIntegral)

/-- **Immunity-age reinfection model: bifurcation coefficient.** The source's coefficient `a`
of the quadratic nonlinearity at `(P₀, β̄*)`, eq. (3), with its misprint corrected: with `K` the
`infectivity`, `J` the `reinfectionIntegral` and `β̄*` the `criticalBeta`, `a` is `(2 u / Λ) K`
times
`β̄* J (α (σ + u) / (α + u) + γ_A (1 - ρ) σ / (γ_A + u) + γ_I ρ σ / (γ_I + μ + u))`
`- u / (α + u) (β_s + α β̄* J) (1 + (1 - ρ) σ / u + (γ_I + u) ρ σ / (u (γ_I + μ + u)))`
`- α u / (α + u) (β̄*)² K ∫₀^∞ β_{r0}(τ) e^{-u τ} ∫₀^τ β_{r0}(h) dh dτ`.
The source's eq. (3) prints the term `(γ_I + u) ρ σ / (γ_I + μ + u)`, without the factor
`1 / u`; the term here is `x̂₄ (1 + γ_I / u)` for the component `x̂₄ = ρ σ / (γ_I + μ + u)` of the
source's kernel vector `x̂` (§2).

Source: S. Jing, L. Xue and J. Yang, *Backward bifurcation arising from decline of immunity
against emerging infectious diseases*, Applied Mathematics Letters 158 (2024), 109241 (preprint
arXiv:2406.01957), eq. (3) and §2. -/
noncomputable def bifurcationCoefficient : ℝ :=
  2 * p.u / p.Λ * p.infectivity *
    (p.criticalBeta * p.reinfectionIntegral *
        (p.α * (p.σ + p.u) / (p.α + p.u) + p.γA * (1 - p.ρ) * p.σ / (p.γA + p.u) +
          p.γI * p.ρ * p.σ / (p.γI + p.μ + p.u)) -
      p.u / (p.α + p.u) * (p.βs + p.α * p.criticalBeta * p.reinfectionIntegral) *
        (1 + (1 - p.ρ) * p.σ / p.u + (p.γI + p.u) * p.ρ * p.σ / (p.u * (p.γI + p.μ + p.u))) -
      p.α * p.u / (p.α + p.u) * p.criticalBeta ^ 2 * p.infectivity *
        ∫ τ in Ioi 0, p.βr0 τ * exp (-p.u * τ) * ∫ h in (0 : ℝ)..τ, p.βr0 h)

/-- **Immunity-age reinfection model: transcritical bifurcation.** The predicate that the
disease-free equilibrium `P₀` undergoes a transcritical bifurcation at the critical reinfection
scale `β̄*` (`criticalBeta`) along a branch of equilibria parametrized by the latent level `E`,
whose reinfection scale has slope `slope ≠ 0` against `E` at `E = 0`: there are
`δ > 0` and, for `0 < |s| < δ`, equilibria `φ s` with `E = s` at reinfection scales `b s`, where
`b 0 = β̄*` and `b` has derivative `slope` at `0`; the equilibria with `s > 0` are nonnegative;
`φ s` tends to `P₀` in `ℝ⁴ × L¹(0, ∞)` (`State.l1Dist`) as `s → 0`; and every equilibrium `x`
with `E ≠ 0` within `δ` of `P₀`, at a reinfection scale `β̄` within `δ` of `β̄*`, has the branch's
reinfection scale: `β̄ = b x.E`.

Source: S. Jing, L. Xue and J. Yang, *Backward bifurcation arising from decline of immunity
against emerging infectious diseases*, Applied Mathematics Letters 158 (2024), 109241 (preprint
arXiv:2406.01957), Theorem 1.1 and §2. -/
def HasTranscriticalBifurcation (slope : ℝ) : Prop :=
  slope ≠ 0 ∧ ∃ δ > 0, ∃ (b : ℝ → ℝ) (φ : ℝ → State),
    b 0 = p.criticalBeta ∧ HasDerivAt b slope 0 ∧
    (∀ s ∈ Ioo (-δ) δ, s ≠ 0 → p.IsEquilibrium (b s) (φ s) ∧ (φ s).E = s) ∧
    (∀ s ∈ Ioo 0 δ, (φ s).Nonneg) ∧
    Tendsto (fun s => (φ s).l1Dist p.diseaseFreeEquilibrium) (𝓝[≠] 0) (𝓝 0) ∧
    ∀ βbar x, |βbar - p.criticalBeta| < δ →
      x.l1Dist p.diseaseFreeEquilibrium < ENNReal.ofReal δ →
      p.IsEquilibrium βbar x → x.E ≠ 0 → βbar = b x.E

variable {p}

-- Integrability of the reinfection profile against an exponential decay.
theorem Admissible.integrableOn_βr0_mul_exp (hp : p.Admissible) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun τ => p.βr0 τ * exp (-c * τ)) (Ioi 0) := by
  have hmeas : AEStronglyMeasurable p.βr0 (volume.restrict (Ioi (0 : ℝ))) :=
    ((aemeasurable_restrict_of_monotoneOn measurableSet_Ici hp.βr0_monotoneOn).mono_set
      Ioi_subset_Ici_self).aestronglyMeasurable
  refine Integrable.bdd_mul (c := 1) (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0) hmeas ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ => ?_
  have h0 := hp.βr0_pos τ (le_of_lt hτ)
  rw [Real.norm_eq_abs, abs_of_pos h0]
  exact hp.βr0_le_one τ (le_of_lt hτ)

theorem Admissible.αu_pos (hp : p.Admissible) : 0 < p.α + p.u := add_pos hp.α_pos hp.u_pos

-- `K > 0` and `J > 0` under the source's hypotheses.
theorem infectivity_pos (hp : p.Admissible) : 0 < p.infectivity := by
  have h1 : 0 ≤ 1 - p.ρ := sub_nonneg.mpr hp.ρ_le_one
  have hA : 0 ≤ (1 - p.ρ) * p.σ * p.ε / (p.γA + p.u) := by
    have := hp.σ_pos; have := hp.ε_pos; have := hp.γA_pos; have := hp.u_pos
    positivity
  have hI : 0 < p.ρ * p.σ / (p.γI + p.μ + p.u) := by
    have := hp.ρ_pos; have := hp.σ_pos; have := hp.γI_pos; have := hp.μ_pos; have := hp.u_pos
    positivity
  unfold infectivity
  linarith [hp.θ_pos]

theorem reinfectionIntegral_pos (hp : p.Admissible) : 0 < p.reinfectionIntegral := by
  have hpos : ∀ τ ∈ Ioi (0 : ℝ), 0 < p.βr0 τ * exp (-p.u * τ) := fun τ hτ =>
    mul_pos (hp.βr0_pos τ (le_of_lt hτ)) (exp_pos _)
  unfold reinfectionIntegral
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ => (hpos τ hτ).le)
    (hp.integrableOn_βr0_mul_exp hp.u_pos)]
  have : Function.support (fun τ => p.βr0 τ * exp (-p.u * τ)) ∩ Ioi 0 = Ioi 0 :=
    inter_eq_right.mpr fun τ hτ => (hpos τ hτ).ne'
  rw [this, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

-- `∫₀^∞ e^{-c τ} dτ = 1 / c` for `c > 0`.
private theorem integral_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) :
    ∫ τ in Ioi (0 : ℝ), exp (-c * τ) = 1 / c := by
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hc) 0, mul_zero, exp_zero, div_neg, neg_div, neg_neg]

theorem integrableOn_diseaseFreeEquilibrium_r (hu : 0 < p.u) :
    IntegrableOn p.diseaseFreeEquilibrium.r (Ioi 0) :=
  (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hu) 0).const_mul _

-- The total population at the disease-free equilibrium is `N₀ = Λ / u` (under
-- `Params.Admissible`).
theorem diseaseFreeEquilibrium_total (hp : p.Admissible) :
    p.diseaseFreeEquilibrium.total = p.Λ / p.u := by
  have hu := hp.u_pos
  have hαu := hp.αu_pos
  have hint : ∫ τ in Ioi 0, p.diseaseFreeEquilibrium.r τ = p.α * p.Λ / (p.α + p.u) * (1 / p.u) := by
    simp only [diseaseFreeEquilibrium]
    rw [integral_const_mul, integral_exp_neg_mul_Ioi hu]
  simp only [State.total, hint]
  simp only [diseaseFreeEquilibrium]
  field_simp
  ring

theorem infectiousFraction_diseaseFreeEquilibrium :
    p.infectiousFraction p.diseaseFreeEquilibrium = 0 := by
  simp [infectiousFraction, diseaseFreeEquilibrium]

-- Under `Params.Admissible`, the disease-free equilibrium `P₀` is an equilibrium for every
-- reinfection scale `βbar`.
theorem isEquilibrium_diseaseFreeEquilibrium (hp : p.Admissible) (βbar : ℝ) :
    p.IsEquilibrium βbar p.diseaseFreeEquilibrium := by
  have hu := hp.u_pos
  have hαu := hp.αu_pos
  refine ⟨integrableOn_diseaseFreeEquilibrium_r hu, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine IntegrableOn.congr_fun
      ((hp.integrableOn_βr0_mul_exp hu).const_mul (p.α * p.Λ / (p.α + p.u)))
      (fun τ _ => ?_) measurableSet_Ioi
    simp only [diseaseFreeEquilibrium]
    ring
  · rw [infectiousFraction_diseaseFreeEquilibrium]
    simp only [diseaseFreeEquilibrium]
    field_simp
    ring
  · rw [infectiousFraction_diseaseFreeEquilibrium]
    simp [diseaseFreeEquilibrium]
  · simp [diseaseFreeEquilibrium]
  · simp [diseaseFreeEquilibrium]
  · intro τ _
    rw [infectiousFraction_diseaseFreeEquilibrium]
    have hcalc : ∫ h in (0 : ℝ)..τ, (βbar * p.βr0 h * 0 + p.u) * p.diseaseFreeEquilibrium.r h =
        p.α * p.Λ / (p.α + p.u) * (1 - exp (-p.u * τ)) := by
      simp only [diseaseFreeEquilibrium, mul_zero, zero_add]
      have : (fun h => p.u * (p.α * p.Λ / (p.α + p.u) * exp (-p.u * h))) =
          fun h => p.u * (p.α * p.Λ / (p.α + p.u)) * exp (-p.u * h) := by
        funext h; ring
      rw [this, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left (fun h => exp h) (neg_ne_zero.mpr hu.ne'),
        integral_exp]
      simp only [mul_zero, smul_eq_mul, exp_zero]
      field_simp
      ring
    rw [hcalc]
    simp only [diseaseFreeEquilibrium]
    ring

-- Under `Params.Admissible`, the basic reproduction number is
-- `R₀ = u K (β_s + α β̄ J) / ((σ + u) (α + u))`, with `K` the `infectivity` and `J` the
-- `reinfectionIntegral`.
theorem reproductionNumber_eq (hp : p.Admissible) (βbar : ℝ) :
    p.reproductionNumber βbar = p.u * p.infectivity * (p.βs + p.α * βbar * p.reinfectionIntegral) /
      ((p.σ + p.u) * (p.α + p.u)) := by
  have hu := hp.u_pos
  have hαu := hp.αu_pos
  have hΛ := hp.Λ_pos
  have hσu : 0 < p.σ + p.u := add_pos hp.σ_pos hu
  have hint : ∫ τ in Ioi 0, βbar * p.βr0 τ * p.diseaseFreeEquilibrium.r τ =
      βbar * (p.α * p.Λ / (p.α + p.u)) * p.reinfectionIntegral := by
    have : (fun τ => βbar * p.βr0 τ * p.diseaseFreeEquilibrium.r τ) =
        fun τ => βbar * (p.α * p.Λ / (p.α + p.u)) * (p.βr0 τ * exp (-p.u * τ)) := by
      funext τ; simp only [diseaseFreeEquilibrium]; ring
    rw [this, integral_const_mul, reinfectionIntegral]
  rw [reproductionNumber, hint, diseaseFreeEquilibrium_total hp]
  simp only [diseaseFreeEquilibrium]
  field_simp

-- Under `Params.Admissible`, `R₀ = 1 + c (β̄ - β̄*)` with `c = u K α J / ((σ + u) (α + u)) > 0`
-- (`reproductionNumber_coeff_pos`): `R₀` is increasing and affine in `β̄`, equal to `1` at `β̄*`.
theorem reproductionNumber_eq_one_add (hp : p.Admissible) (βbar : ℝ) :
    p.reproductionNumber βbar = 1 + p.u * p.infectivity * p.α * p.reinfectionIntegral /
      ((p.σ + p.u) * (p.α + p.u)) * (βbar - p.criticalBeta) := by
  have hu := hp.u_pos
  have hαu := hp.αu_pos
  have hα := hp.α_pos
  have hσu : 0 < p.σ + p.u := add_pos hp.σ_pos hu
  have hK := infectivity_pos hp
  have hJ := reinfectionIntegral_pos hp
  rw [reproductionNumber_eq hp, criticalBeta]
  field_simp
  ring

-- The slope of `R₀` in `β̄` is positive.
theorem reproductionNumber_coeff_pos (hp : p.Admissible) :
    0 < p.u * p.infectivity * p.α * p.reinfectionIntegral / ((p.σ + p.u) * (p.α + p.u)) := by
  have hu := hp.u_pos
  have hαu := hp.αu_pos
  have hα := hp.α_pos
  have hσu : 0 < p.σ + p.u := add_pos hp.σ_pos hu
  have hK := infectivity_pos hp
  have hJ := reinfectionIntegral_pos hp
  positivity

-- Under `Params.Admissible`, `R₀ = 1` at the critical reinfection scale `β̄*`.
theorem reproductionNumber_criticalBeta (hp : p.Admissible) :
    p.reproductionNumber p.criticalBeta = 1 := by
  rw [reproductionNumber_eq_one_add hp]
  simp

-- Under `Params.Admissible`, `R₀ < 1` exactly below the critical reinfection scale `β̄*`.
theorem reproductionNumber_lt_one_iff (hp : p.Admissible) {βbar : ℝ} :
    p.reproductionNumber βbar < 1 ↔ βbar < p.criticalBeta := by
  rw [reproductionNumber_eq_one_add hp]
  have hc := reproductionNumber_coeff_pos hp
  constructor
  · intro h
    by_contra hle
    push Not at hle
    nlinarith
  · intro h
    nlinarith

-- Under `Params.Admissible`, `R₀ = 1` exactly at the critical reinfection scale `β̄*`.
theorem reproductionNumber_eq_one_iff (hp : p.Admissible) {βbar : ℝ} :
    p.reproductionNumber βbar = 1 ↔ βbar = p.criticalBeta := by
  rw [reproductionNumber_eq_one_add hp]
  have hc := reproductionNumber_coeff_pos hp
  constructor
  · intro h
    have : p.u * p.infectivity * p.α * p.reinfectionIntegral / ((p.σ + p.u) * (p.α + p.u)) *
        (βbar - p.criticalBeta) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hc.ne'
    · linarith
  · intro h
    simp [h]

-- Under `Params.Admissible`, `R₀ > 1` exactly above the critical reinfection scale `β̄*`.
theorem one_lt_reproductionNumber_iff (hp : p.Admissible) {βbar : ℝ} :
    1 < p.reproductionNumber βbar ↔ p.criticalBeta < βbar := by
  rw [reproductionNumber_eq_one_add hp]
  have hc := reproductionNumber_coeff_pos hp
  constructor
  · intro h
    by_contra hle
    push Not at hle
    nlinarith
  · intro h
    nlinarith

-- Under `Params.Admissible`, the critical reinfection scale `β̄*` is positive exactly when
-- transmission to susceptible individuals alone is subcritical: `R₀ < 1` at `β̄ = 0`.
theorem criticalBeta_pos_iff (hp : p.Admissible) :
    0 < p.criticalBeta ↔ p.reproductionNumber 0 < 1 :=
  (reproductionNumber_lt_one_iff hp).symm

theorem abs_E_le_l1Dist_diseaseFreeEquilibrium (x : State) :
    ENNReal.ofReal |x.E| ≤ x.l1Dist p.diseaseFreeEquilibrium := by
  simpa [diseaseFreeEquilibrium] using x.abs_E_sub_le_l1Dist p.diseaseFreeEquilibrium

-- A transcritical bifurcation with negative slope is backward: arbitrarily close to `β̄*` and
-- `P₀` there are nonnegative equilibria with `E > 0` at reinfection scales with `R₀ < 1`, and every
-- equilibrium with `E > 0` close enough to `P₀`, at a reinfection scale close enough to `β̄*`, has
-- `R₀ < 1` (under `Params.Admissible`).
theorem HasTranscriticalBifurcation.backward (hp : p.Admissible) {m : ℝ}
    (h : p.HasTranscriticalBifurcation m) (hm : m < 0) :
    (∀ η > 0, ∃ βbar x, |βbar - p.criticalBeta| < η ∧
      x.l1Dist p.diseaseFreeEquilibrium < ENNReal.ofReal η ∧
      p.IsEquilibrium βbar x ∧ x.Nonneg ∧ 0 < x.E ∧ p.reproductionNumber βbar < 1) ∧
    ∃ δ > 0, ∀ βbar x, |βbar - p.criticalBeta| < δ →
      x.l1Dist p.diseaseFreeEquilibrium < ENNReal.ofReal δ →
      p.IsEquilibrium βbar x → 0 < x.E → p.reproductionNumber βbar < 1 := by
  obtain ⟨-, δ, hδ, b, φ, hb0, hderiv, hex, hnn, htend, huniq⟩ := h
  have hsub : Ioi (0 : ℝ) ⊆ {0}ᶜ := fun s hs => mem_compl_singleton_iff.mpr (ne_of_gt hs)
  -- Along the branch, `b s < β̄*` for small `s > 0`.
  have hslope : ∀ᶠ s in 𝓝[>] (0 : ℝ), b s < p.criticalBeta := by
    have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℝ), slope b 0 s < 0 :=
      (hasDerivAt_iff_tendsto_slope.mp hderiv).eventually (gt_mem_nhds hm)
    filter_upwards [nhdsWithin_mono _ hsub h1, self_mem_nhdsWithin] with s hs1 (hs2 : 0 < s)
    rw [slope_def_field, sub_zero, hb0] at hs1
    have := (div_neg_iff.mp hs1)
    rcases this with ⟨_, h3⟩ | ⟨h3, _⟩
    · linarith
    · linarith
  refine ⟨fun η hη => ?_, ?_⟩
  · have hb : ∀ᶠ s in 𝓝[>] (0 : ℝ), |b s - p.criticalBeta| < η := by
      have := hderiv.continuousAt.tendsto
      rw [hb0] at this
      have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), |b s - p.criticalBeta| < η :=
        (Metric.tendsto_nhds.mp this η hη).mono fun s hs => by simpa [Real.dist_eq] using hs
      exact nhdsWithin_le_nhds h2
    have hd : ∀ᶠ s in 𝓝[>] (0 : ℝ), (φ s).l1Dist p.diseaseFreeEquilibrium < ENNReal.ofReal η :=
      nhdsWithin_mono _ hsub (htend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη)))
    have hI : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 δ := Ioo_mem_nhdsGT hδ
    obtain ⟨s, hs1, hs2, hs3, hs4⟩ := (hslope.and (hb.and (hd.and hI))).exists
    have hs0 : s ≠ 0 := ne_of_gt hs4.1
    obtain ⟨heq, hE⟩ := hex s ⟨by linarith [hs4.1], hs4.2⟩ hs0
    exact ⟨b s, φ s, hs2, hs3, heq, hnn s hs4, by rw [hE]; exact hs4.1,
      (reproductionNumber_lt_one_iff hp).mpr hs1⟩
  · obtain ⟨δ₁, hδ₁, hδ₁s⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).mp hslope
    refine ⟨min δ δ₁, lt_min hδ hδ₁, fun βbar x hβ hx heq hE => ?_⟩
    have hβδ : |βbar - p.criticalBeta| < δ := lt_of_lt_of_le hβ (min_le_left _ _)
    have hxδ : x.l1Dist p.diseaseFreeEquilibrium < ENNReal.ofReal δ :=
      lt_of_lt_of_le hx (ENNReal.ofReal_le_ofReal (min_le_left _ _))
    have hβb := huniq βbar x hβδ hxδ heq (ne_of_gt hE)
    have hEδ₁ : x.E < δ₁ := by
      have h1 := lt_of_le_of_lt (abs_E_le_l1Dist_diseaseFreeEquilibrium (p := p) x) hx
      rw [ENNReal.ofReal_lt_ofReal_iff (lt_min hδ hδ₁), abs_of_pos hE] at h1
      exact lt_of_lt_of_le h1 (min_le_right _ _)
    have hlt : b x.E < p.criticalBeta := hδ₁s ⟨hE, hEδ₁⟩
    rw [hβb]
    exact (reproductionNumber_lt_one_iff hp).mpr hlt

-- A transcritical bifurcation with positive slope is forward: arbitrarily close to `β̄*` and
-- `P₀` there are nonnegative equilibria with `E > 0` at reinfection scales with `R₀ > 1`, and every
-- equilibrium with `E > 0` close enough to `P₀`, at a reinfection scale close enough to `β̄*`, has
-- `R₀ > 1` (under `Params.Admissible`).
theorem HasTranscriticalBifurcation.forward (hp : p.Admissible) {m : ℝ}
    (h : p.HasTranscriticalBifurcation m) (hm : 0 < m) :
    (∀ η > 0, ∃ βbar x, |βbar - p.criticalBeta| < η ∧
      x.l1Dist p.diseaseFreeEquilibrium < ENNReal.ofReal η ∧
      p.IsEquilibrium βbar x ∧ x.Nonneg ∧ 0 < x.E ∧ 1 < p.reproductionNumber βbar) ∧
    ∃ δ > 0, ∀ βbar x, |βbar - p.criticalBeta| < δ →
      x.l1Dist p.diseaseFreeEquilibrium < ENNReal.ofReal δ →
      p.IsEquilibrium βbar x → 0 < x.E → 1 < p.reproductionNumber βbar := by
  obtain ⟨-, δ, hδ, b, φ, hb0, hderiv, hex, hnn, htend, huniq⟩ := h
  have hsub : Ioi (0 : ℝ) ⊆ {0}ᶜ := fun s hs => mem_compl_singleton_iff.mpr (ne_of_gt hs)
  have hslope : ∀ᶠ s in 𝓝[>] (0 : ℝ), p.criticalBeta < b s := by
    have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℝ), 0 < slope b 0 s :=
      (hasDerivAt_iff_tendsto_slope.mp hderiv).eventually (lt_mem_nhds hm)
    filter_upwards [nhdsWithin_mono _ hsub h1, self_mem_nhdsWithin] with s hs1 (hs2 : 0 < s)
    rw [slope_def_field, sub_zero, hb0] at hs1
    have := (div_pos_iff.mp hs1)
    rcases this with ⟨h3, _⟩ | ⟨_, h3⟩
    · linarith
    · linarith
  refine ⟨fun η hη => ?_, ?_⟩
  · have hb : ∀ᶠ s in 𝓝[>] (0 : ℝ), |b s - p.criticalBeta| < η := by
      have := hderiv.continuousAt.tendsto
      rw [hb0] at this
      have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), |b s - p.criticalBeta| < η :=
        (Metric.tendsto_nhds.mp this η hη).mono fun s hs => by simpa [Real.dist_eq] using hs
      exact nhdsWithin_le_nhds h2
    have hd : ∀ᶠ s in 𝓝[>] (0 : ℝ), (φ s).l1Dist p.diseaseFreeEquilibrium < ENNReal.ofReal η :=
      nhdsWithin_mono _ hsub (htend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη)))
    have hI : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 δ := Ioo_mem_nhdsGT hδ
    obtain ⟨s, hs1, hs2, hs3, hs4⟩ := (hslope.and (hb.and (hd.and hI))).exists
    have hs0 : s ≠ 0 := ne_of_gt hs4.1
    obtain ⟨heq, hE⟩ := hex s ⟨by linarith [hs4.1], hs4.2⟩ hs0
    exact ⟨b s, φ s, hs2, hs3, heq, hnn s hs4, by rw [hE]; exact hs4.1,
      (one_lt_reproductionNumber_iff hp).mpr hs1⟩
  · obtain ⟨δ₁, hδ₁, hδ₁s⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).mp hslope
    refine ⟨min δ δ₁, lt_min hδ hδ₁, fun βbar x hβ hx heq hE => ?_⟩
    have hβδ : |βbar - p.criticalBeta| < δ := lt_of_lt_of_le hβ (min_le_left _ _)
    have hxδ : x.l1Dist p.diseaseFreeEquilibrium < ENNReal.ofReal δ :=
      lt_of_lt_of_le hx (ENNReal.ofReal_le_ofReal (min_le_left _ _))
    have hβb := huniq βbar x hβδ hxδ heq (ne_of_gt hE)
    have hEδ₁ : x.E < δ₁ := by
      have h1 := lt_of_le_of_lt (abs_E_le_l1Dist_diseaseFreeEquilibrium (p := p) x) hx
      rw [ENNReal.ofReal_lt_ofReal_iff (lt_min hδ hδ₁), abs_of_pos hE] at h1
      exact lt_of_lt_of_le h1 (min_le_right _ _)
    have hlt : p.criticalBeta < b x.E := hδ₁s ⟨hE, hEδ₁⟩
    rw [hβb]
    exact (one_lt_reproductionNumber_iff hp).mpr hlt

end Params

end Domains.Biology.Epidemiology.ImmunityAgeReinfection
