/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Domains.Biology.Epidemiology.SISVaccination
import Mathlib.Tactic.FinCases

/-!
# Control reproduction number and critical vaccination rate with asymptomatic carriers

Buonomo, Della Marca, d'Onofrio and Groppi (2022) model COVID-19 vaccine hesitancy with
susceptible `S`, exposed `E`, asymptomatic infectious `I_a`, symptomatic infectious `I_s` and
vaccinated `V` individuals, and an information index `M` that summarizes past symptomatic
prevalence. With the force of infection `β (ε_a I_a + ε_s I_s)` and the vaccination rate
`φ₀ + φ₁(M)`, their Eqs. (3a)–(3f) read

  `S' = Λ - (φ₀ + φ₁(M)) S - β S (ε_a I_a + ε_s I_s) - μ S`,
  `E' = β (S + σ V) (ε_a I_a + ε_s I_s) - (ρ + μ) E`,
  `I_a' = ρ E - (η + ν_a + μ) I_a`,
  `I_s' = η I_a - (ν_s + δ + μ) I_s`,
  `V' = (φ₀ + φ₁(M)) S - σ β V (ε_a I_a + ε_s I_s) - μ V`,
  `M' = a (k I_s - M)`.

A state is `x : Fin 6 → ℝ` with `(S, E, I_a, I_s, V, M) = (x 0, x 1, x 2, x 3, x 4, x 5)`. The
source takes positive rates, a vaccine failure factor `σ ∈ [0, 1)`, a constant vaccination rate
`φ₀ > 0` and a continuous increasing `φ₁` with `φ₁(0) = 0` and `sup φ₁ < 1 - φ₀`. Here `φ₁` is
any function, and each theorem states the hypotheses it uses. All definitions are total and follow
Lean's convention `x / 0 = 0`.

## Main definitions

* `Params`, `forceOfInfection`, `field`: the parameters, the force of infection and the vector
  field of Eqs. (3a)–(3f).
* `dfeSusceptible`, `dfeVaccinated`, `dfe`: the disease-free equilibrium
  `(Λ / (μ + φ₀), 0, 0, 0, Λ φ₀ / (μ (μ + φ₀)), 0)` of Eq. (7).
* `newInfections`, `transfers`, `ngmF`, `ngmV`: the next-generation splitting `ℱ - 𝒱` of the
  infected rates `(E', I_a', I_s')` and its Jacobians `F`, `V` at the disease-free equilibrium.
* `basicReproductionNumber`, `controlReproductionNumber`: `R₀` of Eq. (8) and
  `R_V = R₀ (μ + σ φ₀) / (μ + φ₀)` of Eq. (9).
* `vaccinatedFraction`: the vaccinated fraction `p = V̄ / (S̄ + V̄)` at the disease-free
  equilibrium, Eq. (10).
* `criticalVaccinationRate`: `φ₀ᶜ = μ (R₀ - 1) / (1 - σ R₀)` of Proposition 5.

## Main results

* `dfeSusceptible_add_mul_dfeVaccinated`: the effective susceptible pool
  `S̄ + σ V̄ = Λ (μ + σ φ₀) / (μ (μ + φ₀))`.
* `field_dfe`, `field_eq_zero_iff_eq_dfe`: for `φ₁(0) = 0`, `μ ≠ 0` and `μ + φ₀ ≠ 0` the
  disease-free state is an equilibrium; if also `ρ, η, a ≠ 0`, it is the only equilibrium with
  `I_s = 0`.
* `infectedField_eq`, `hasFDerivAt_newInfections`, `hasFDerivAt_transfers`,
  `hasFDerivAt_infectedField`: the infected rates are `ℱ - 𝒱`, and at the disease-free
  equilibrium their Jacobian in `(E, I_a, I_s)` is `F - V`.
* `ngmF_nonneg`, `ngmV_isNonsingularMMatrix`: `F ≥ 0` and `V` is a nonsingular M-matrix.
* `R0_ngmF_ngmV`, `R0_ngmF_ngmV_of_rate_eq_zero` (Proposition 2): for nonnegative parameters
  and `μ > 0`, `R_V = ρ(F V⁻¹)`, and without vaccination (`φ₀ = 0`) `R₀ = ρ(F V⁻¹)`;
  `basicReproductionNumber_pos`: `R₀ > 0` for `Λ, μ, β, ρ, ε_a > 0` and `η, ν_a, ν_s, δ, ε_s ≥ 0`.
* `vaccinatedFraction_eq`, `controlReproductionNumber_eq`, `controlReproductionNumber_eq_Rv`:
  for `Λ, μ, μ + φ₀ ≠ 0`, `p = φ₀ / (μ + φ₀)` and `R_V = R₀ (1 - (1 - σ) p)` (Eqs. (10)–(11)),
  which is the vaccinated reproduction number `SISVaccination.Rv` with `β / γ = R₀`, coverage
  `p` and efficacy `1 - σ`.
* `controlReproductionNumber_le`, `controlReproductionNumber_eq_iff`,
  `controlReproductionNumber_lt`: for `μ > 0` and `φ₀ ≥ 0`, `R_V ≤ R₀` when `R₀ ≥ 0` and
  `σ ≤ 1`; `R_V = R₀` iff `φ₀ = 0` or `σ = 1` when `R₀ ≠ 0`; and `R_V < R₀` when `R₀ > 0`,
  `σ < 1` and `φ₀ > 0`.
* `controlReproductionNumber_lt_one_iff`, `one_lt_of_inv_basicReproductionNumber_le`,
  `one_lt_controlReproductionNumber_of_lt_criticalVaccinationRate` (Proposition 5): for `μ > 0`
  and `φ₀ ≥ 0`, if `R₀ > 0` and `σ < 1 / R₀`, then `R_V < 1 ↔ φ₀ > φ₀ᶜ`; if `R₀ > 0`, `σ < 1` and
  `σ ≥ 1 / R₀`, then `R₀ > 1` and `R_V > 1`; and if `R₀ ≥ 0`, `σ ≤ 1` and `φ₀ < φ₀ᶜ`, then
  `R_V > 1`.
* `controlReproductionNumber_lt_one_iff_criticalCoverage_lt`: for `R₀ > 0`, `σ < 1`, `Λ ≠ 0`,
  `μ > 0` and `φ₀ ≥ 0`, `R_V < 1 ↔ p > p_c`, with
  `p_c = SISVaccination.criticalCoverage R₀ 1 (1 - σ) = (1 - 1 / R₀) / (1 - σ)`.
* `isHurwitz_iff`, `exists_re_pos_iff`: for nonnegative parameters and `μ > 0`, `F - V` is
  Hurwitz iff `R_V < 1`, and has an eigenvalue with positive real part iff `R_V > 1`.

The information-dependent rate `φ₁` does not appear in `ngmF`, `ngmV` or `R_V`: the infected
rates do not involve `M` (`infectedField_eq`), and `M = 0` at the disease-free equilibrium.

## References

* B. Buonomo, R. Della Marca, A. d'Onofrio and M. Groppi, *A behavioural modelling approach to
  assess the impact of COVID-19 vaccine hesitancy*, J. Theor. Biol. 534 (2022), 110973,
  doi:10.1016/j.jtbi.2021.110973, Sections 2.3–2.5 and 3, Eqs. (2), (3a)–(3f), (7)–(11),
  Propositions 2 and 5.
* P. van den Driessche and J. Watmough, *Reproduction numbers and sub-threshold endemic
  equilibria for compartmental models of disease transmission*, Math. Biosci. 180 (2002),
  29–48.
-/

@[expose] public section

open Matrix

namespace Domains.Biology.Epidemiology.InformationVaccinationAsymptomatic

open MathlibExt.Biology.Epidemiology

/-! ### The model -/

/-- **Parameters of the information-dependent vaccination model.** The net inflow `Λ` of
susceptibles, the natural death rate `μ`, the baseline transmission rate `β`, the infectiousness
factors `ε_a`, `ε_s` of asymptomatic and symptomatic individuals, the latency rate `ρ`, the
symptom-onset rate `η`, the recovery rates `ν_a`, `ν_s`, the disease-induced death rate `δ`, the
vaccine failure factor `σ`, the constant vaccination rate `φ₀`, the information-dependent
vaccination rate `φ₁(M)`, the inverse information delay `a` and the information coverage `k`.

Source: Buonomo, Della Marca, d'Onofrio and Groppi, J. Theor. Biol. 534 (2022), 110973,
Sections 2.1–2.4 and Table 1. -/
structure Params where
  /-- The net inflow `Λ` of susceptibles. -/
  Λ : ℝ
  /-- The natural death rate `μ`. -/
  μ : ℝ
  /-- The baseline transmission rate `β`. -/
  β : ℝ
  /-- The infectiousness factor `ε_a` of asymptomatic infectious individuals. -/
  εa : ℝ
  /-- The infectiousness factor `ε_s` of symptomatic infectious individuals. -/
  εs : ℝ
  /-- The latency rate `ρ`. -/
  ρ : ℝ
  /-- The rate `η` of onset of symptoms. -/
  η : ℝ
  /-- The recovery rate `ν_a` of asymptomatic infectious individuals. -/
  νa : ℝ
  /-- The recovery rate `ν_s` of symptomatic infectious individuals. -/
  νs : ℝ
  /-- The disease-induced death rate `δ`. -/
  δ : ℝ
  /-- The vaccine failure factor `σ`. -/
  σ : ℝ
  /-- The information-independent constant vaccination rate `φ₀`. -/
  φ₀ : ℝ
  /-- The information-dependent vaccination rate `φ₁(M)`. -/
  φ₁ : ℝ → ℝ
  /-- The inverse `a` of the average information delay. -/
  a : ℝ
  /-- The information coverage `k`. -/
  k : ℝ

/-- **Force of infection.** The per-capita infection rate `β (ε_a I_a + ε_s I_s)` of an
unvaccinated susceptible in the state `x`.

Source: Buonomo, Della Marca, d'Onofrio and Groppi, J. Theor. Biol. 534 (2022), 110973,
Section 2.3, Eq. (2). -/
def forceOfInfection (p : Params) (x : Fin 6 → ℝ) : ℝ :=
  p.β * (p.εa * x 2 + p.εs * x 3)

/-- **Vector field of the information-dependent vaccination model.** On states
`x = (S, E, I_a, I_s, V, M)`, with `λ = β (ε_a I_a + ε_s I_s)`:
`S' = Λ - (φ₀ + φ₁(M)) S - λ S - μ S`, `E' = λ (S + σ V) - (ρ + μ) E`,
`I_a' = ρ E - (η + ν_a + μ) I_a`, `I_s' = η I_a - (ν_s + δ + μ) I_s`,
`V' = (φ₀ + φ₁(M)) S - σ λ V - μ V` and `M' = a (k I_s - M)`.

Source: Buonomo, Della Marca, d'Onofrio and Groppi, J. Theor. Biol. 534 (2022), 110973,
Section 2.5, Eqs. (3a)–(3f). -/
def field (p : Params) (x : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![p.Λ - (p.φ₀ + p.φ₁ (x 5)) * x 0 - forceOfInfection p x * x 0 - p.μ * x 0,
    forceOfInfection p x * (x 0 + p.σ * x 4) - (p.ρ + p.μ) * x 1,
    p.ρ * x 1 - (p.η + p.νa + p.μ) * x 2,
    p.η * x 2 - (p.νs + p.δ + p.μ) * x 3,
    (p.φ₀ + p.φ₁ (x 5)) * x 0 - p.σ * forceOfInfection p x * x 4 - p.μ * x 4,
    p.a * (p.k * x 3 - x 5)]

/-! ### The disease-free equilibrium -/

/-- **Susceptibles at the disease-free equilibrium.** `S̄ = Λ / (μ + φ₀)`.

Source: Buonomo, Della Marca, d'Onofrio and Groppi, J. Theor. Biol. 534 (2022), 110973,
Section 3, Eq. (7). -/
noncomputable def dfeSusceptible (p : Params) : ℝ :=
  p.Λ / (p.μ + p.φ₀)

/-- **Vaccinated individuals at the disease-free equilibrium.** `V̄ = Λ φ₀ / (μ (μ + φ₀))`.

Source: Buonomo, Della Marca, d'Onofrio and Groppi, J. Theor. Biol. 534 (2022), 110973,
Section 3, Eq. (7). -/
noncomputable def dfeVaccinated (p : Params) : ℝ :=
  p.Λ * p.φ₀ / (p.μ * (p.μ + p.φ₀))

/-- **Disease-free equilibrium.** The state `(S̄, 0, 0, 0, V̄, 0)`.

Source: Buonomo, Della Marca, d'Onofrio and Groppi, J. Theor. Biol. 534 (2022), 110973,
Section 3, Eq. (7). -/
noncomputable def dfe (p : Params) : Fin 6 → ℝ :=
  ![dfeSusceptible p, 0, 0, 0, dfeVaccinated p, 0]

/-- **Effective susceptible pool at the disease-free equilibrium.** If `μ ≠ 0` and
`μ + φ₀ ≠ 0`, then `S̄ + σ V̄ = Λ (μ + σ φ₀) / (μ (μ + φ₀))`; `S + σ V` is the factor that
multiplies the force of infection in `E'`.

Source: Buonomo, Della Marca, d'Onofrio and Groppi, J. Theor. Biol. 534 (2022), 110973,
Section 3, Eqs. (7) and (9). -/
theorem dfeSusceptible_add_mul_dfeVaccinated {p : Params} (hμ : p.μ ≠ 0)
    (hμφ : p.μ + p.φ₀ ≠ 0) :
    dfeSusceptible p + p.σ * dfeVaccinated p =
      p.Λ * (p.μ + p.σ * p.φ₀) / (p.μ * (p.μ + p.φ₀)) := by
  rw [dfeSusceptible, dfeVaccinated]
  field_simp

/-- **The disease-free state is an equilibrium.** If `φ₁(0) = 0`, `μ ≠ 0` and `μ + φ₀ ≠ 0`, the
field vanishes at `(S̄, 0, 0, 0, V̄, 0)`.

Source: Buonomo, Della Marca, d'Onofrio and Groppi, J. Theor. Biol. 534 (2022), 110973,
Section 3, Eq. (7). -/
theorem field_dfe {p : Params} (hφ₁ : p.φ₁ 0 = 0) (hμ : p.μ ≠ 0) (hμφ : p.μ + p.φ₀ ≠ 0) :
    field p (dfe p) = 0 := by
  funext i
  fin_cases i
  · change p.Λ - (p.φ₀ + p.φ₁ 0) * dfeSusceptible p -
        p.β * (p.εa * 0 + p.εs * 0) * dfeSusceptible p - p.μ * dfeSusceptible p = 0
    rw [hφ₁, dfeSusceptible]
    field_simp
    ring
  · simp [field, dfe, forceOfInfection]
  · simp [field, dfe]
  · simp [field, dfe]
  · change (p.φ₀ + p.φ₁ 0) * dfeSusceptible p -
        p.σ * (p.β * (p.εa * 0 + p.εs * 0)) * dfeVaccinated p - p.μ * dfeVaccinated p = 0
    rw [hφ₁, dfeSusceptible, dfeVaccinated]
    field_simp
    ring
  · simp [field, dfe]

/-- **Uniqueness of the disease-free equilibrium.** If `φ₁(0) = 0`, `μ ≠ 0`, `μ + φ₀ ≠ 0` and
`ρ, η, a ≠ 0`, a state with no symptomatic infectious individuals (`I_s = 0`) is an equilibrium
iff it is `(S̄, 0, 0, 0, V̄, 0)`.

Source: Buonomo, Della Marca, d'Onofrio and Groppi, J. Theor. Biol. 534 (2022), 110973,
Section 3, Eq. (7). -/
theorem field_eq_zero_iff_eq_dfe {p : Params} (hφ₁ : p.φ₁ 0 = 0) (hμ : p.μ ≠ 0)
    (hμφ : p.μ + p.φ₀ ≠ 0) (hρ : p.ρ ≠ 0) (hη : p.η ≠ 0) (ha : p.a ≠ 0) {x : Fin 6 → ℝ}
    (hx : x 3 = 0) : field p x = 0 ↔ x = dfe p := by
  refine ⟨fun h => ?_, fun h => h ▸ field_dfe hφ₁ hμ hμφ⟩
  have h0 : p.Λ - (p.φ₀ + p.φ₁ (x 5)) * x 0 - forceOfInfection p x * x 0 - p.μ * x 0 = 0 :=
    congrFun h 0
  have h2 : p.ρ * x 1 - (p.η + p.νa + p.μ) * x 2 = 0 := congrFun h 2
  have h3 : p.η * x 2 - (p.νs + p.δ + p.μ) * x 3 = 0 := congrFun h 3
  have h4 : (p.φ₀ + p.φ₁ (x 5)) * x 0 - p.σ * forceOfInfection p x * x 4 - p.μ * x 4 = 0 :=
    congrFun h 4
  have h5 : p.a * (p.k * x 3 - x 5) = 0 := congrFun h 5
  have hx2 : x 2 = 0 := by
    rw [hx, mul_zero, sub_zero] at h3
    exact (mul_eq_zero.1 h3).resolve_left hη
  have hx1 : x 1 = 0 := by
    rw [hx2, mul_zero, sub_zero] at h2
    exact (mul_eq_zero.1 h2).resolve_left hρ
  have hx5 : x 5 = 0 := by
    rw [hx, mul_zero, zero_sub] at h5
    exact neg_eq_zero.1 ((mul_eq_zero.1 h5).resolve_left ha)
  have hF : forceOfInfection p x = 0 := by simp [forceOfInfection, hx2, hx]
  rw [hx5, hφ₁, add_zero, hF, zero_mul, sub_zero] at h0
  rw [hx5, hφ₁, add_zero, hF, mul_zero, zero_mul, sub_zero] at h4
  have hx0 : x 0 = dfeSusceptible p := by
    rw [dfeSusceptible, eq_div_iff hμφ]
    linarith
  have hx4 : x 4 = dfeVaccinated p := by
    rw [dfeVaccinated, eq_div_iff (mul_ne_zero hμ hμφ)]
    rw [hx0, dfeSusceptible] at h4
    field_simp at h4
    linarith
  funext i
  fin_cases i
  · exact hx0
  · exact hx1
  · exact hx2
  · exact hx
  · exact hx4
  · exact hx5

/-! ### The next-generation matrix -/

/-- **New-infection rates.** For the infected compartments `y = (E, I_a, I_s)` at susceptible
level `S` and vaccinated level `V`, `ℱ = (β (ε_a I_a + ε_s I_s) (S + σ V), 0, 0)`: new
infections enter only `E`.

Source: Buonomo, Della Marca, d'Onofrio and Groppi, J. Theor. Biol. 534 (2022), 110973,
Section 3, text before Proposition 2 (the Jacobians `F` and `V` of new infections and of the
other transfers at the disease-free equilibrium). -/
def newInfections (p : Params) (S V : ℝ) (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![p.β * (p.εa * y 1 + p.εs * y 2) * (S + p.σ * V), 0, 0]

/-- **Transfer rates.** For the infected compartments `y = (E, I_a, I_s)`,
`𝒱 = ((ρ + μ) E, -ρ E + (η + ν_a + μ) I_a, -η I_a + (ν_s + δ + μ) I_s)`.

Source: Buonomo, Della Marca, d'Onofrio and Groppi, J. Theor. Biol. 534 (2022), 110973,
Section 3, text before Proposition 2 (the Jacobians `F` and `V` of new infections and of the
other transfers at the disease-free equilibrium). -/
def transfers (p : Params) (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(p.ρ + p.μ) * y 0, -(p.ρ * y 0) + (p.η + p.νa + p.μ) * y 1,
    -(p.η * y 1) + (p.νs + p.δ + p.μ) * y 2]

/-- **New-infection Jacobian at the disease-free equilibrium.** With the effective susceptible
pool `S̄ + σ V̄`, `F = [[0, β ε_a (S̄ + σ V̄), β ε_s (S̄ + σ V̄)], [0, 0, 0], [0, 0, 0]]`.

Source: Buonomo, Della Marca, d'Onofrio and Groppi, J. Theor. Biol. 534 (2022), 110973,
Section 3, text before Proposition 2 (the Jacobians `F` and `V` of new infections and of the
other transfers at the disease-free equilibrium). -/
noncomputable def ngmF (p : Params) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, p.β * p.εa * (dfeSusceptible p + p.σ * dfeVaccinated p),
      p.β * p.εs * (dfeSusceptible p + p.σ * dfeVaccinated p);
    0, 0, 0;
    0, 0, 0]

/-- **Transfer Jacobian.**
`V = [[ρ + μ, 0, 0], [-ρ, η + ν_a + μ, 0], [0, -η, ν_s + δ + μ]]`.

Source: Buonomo, Della Marca, d'Onofrio and Groppi, J. Theor. Biol. 534 (2022), 110973,
Section 3, text before Proposition 2 (the Jacobians `F` and `V` of new infections and of the
other transfers at the disease-free equilibrium). -/
def ngmV (p : Params) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![p.ρ + p.μ, 0, 0;
    -p.ρ, p.η + p.νa + p.μ, 0;
    0, -p.η, p.νs + p.δ + p.μ]

/-- **The infected rates split as `ℱ - 𝒱`.** For every state
`x = (S, E, I_a, I_s, V, M)`, `(E', I_a', I_s') = ℱ(S, V; E, I_a, I_s) - 𝒱(E, I_a, I_s)`; in
particular the infected rates involve neither `M` nor `φ₁`.

Source: Buonomo, Della Marca, d'Onofrio and Groppi, J. Theor. Biol. 534 (2022), 110973,
Section 2.5, Eqs. (3b)–(3d). -/
theorem infectedField_eq (p : Params) (x : Fin 6 → ℝ) :
    ![field p x 1, field p x 2, field p x 3] =
      newInfections p (x 0) (x 4) ![x 1, x 2, x 3] - transfers p ![x 1, x 2, x 3] := by
  funext i
  fin_cases i <;> simp [field, forceOfInfection, newInfections, transfers] <;> ring

/-- **`F` is the Jacobian of `ℱ`.** With `S = S̄` and `V = V̄` held at their disease-free
values, `ℱ` has derivative `F` in `(E, I_a, I_s)` at `E = I_a = I_s = 0`.

Source: Buonomo, Della Marca, d'Onofrio and Groppi, J. Theor. Biol. 534 (2022), 110973,
Section 3, text before Proposition 2 (the Jacobians `F` and `V` of new infections and of the
other transfers at the disease-free equilibrium). -/
theorem hasFDerivAt_newInfections (p : Params) :
    HasFDerivAt (newInfections p (dfeSusceptible p) (dfeVaccinated p))
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (ngmF p))) 0 := by
  have : newInfections p (dfeSusceptible p) (dfeVaccinated p) =
      ⇑(LinearMap.toContinuousLinearMap (Matrix.toLin' (ngmF p))) := by
    funext y i
    fin_cases i <;> simp [newInfections, ngmF, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  rw [this]
  exact ContinuousLinearMap.hasFDerivAt _

/-- **`V` is the Jacobian of `𝒱`.** The transfer rates are linear with matrix `V`.

Source: Buonomo, Della Marca, d'Onofrio and Groppi, J. Theor. Biol. 534 (2022), 110973,
Section 3, text before Proposition 2 (the Jacobians `F` and `V` of new infections and of the
other transfers at the disease-free equilibrium). -/
theorem hasFDerivAt_transfers (p : Params) :
    HasFDerivAt (transfers p) (LinearMap.toContinuousLinearMap (Matrix.toLin' (ngmV p))) 0 := by
  have : transfers p = ⇑(LinearMap.toContinuousLinearMap (Matrix.toLin' (ngmV p))) := by
    funext y i
    fin_cases i <;> simp [transfers, ngmV, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [this]
  exact ContinuousLinearMap.hasFDerivAt _

/-- **The infected-block Jacobian is `F - V`.** The infected rates `(E', I_a', I_s')`, as
functions of `(E, I_a, I_s)` with `S = S̄`, `V = V̄` and `M = 0`, have derivative `F - V` at
`E = I_a = I_s = 0`.

Source: Buonomo, Della Marca, d'Onofrio and Groppi, J. Theor. Biol. 534 (2022), 110973,
Section 3, text before Proposition 2 (the Jacobians `F` and `V` of new infections and of the
other transfers at the disease-free equilibrium). -/
theorem hasFDerivAt_infectedField (p : Params) :
    HasFDerivAt (fun y : Fin 3 → ℝ =>
        ![field p ![dfeSusceptible p, y 0, y 1, y 2, dfeVaccinated p, 0] 1,
          field p ![dfeSusceptible p, y 0, y 1, y 2, dfeVaccinated p, 0] 2,
          field p ![dfeSusceptible p, y 0, y 1, y 2, dfeVaccinated p, 0] 3])
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (ngmF p - ngmV p))) 0 := by
  have : (fun y : Fin 3 → ℝ =>
      ![field p ![dfeSusceptible p, y 0, y 1, y 2, dfeVaccinated p, 0] 1,
        field p ![dfeSusceptible p, y 0, y 1, y 2, dfeVaccinated p, 0] 2,
        field p ![dfeSusceptible p, y 0, y 1, y 2, dfeVaccinated p, 0] 3]) =
      fun y => newInfections p (dfeSusceptible p) (dfeVaccinated p) y - transfers p y := by
    funext y i
    fin_cases i <;> simp [field, forceOfInfection, newInfections, transfers] <;> ring
  rw [this, map_sub, map_sub]
  exact (hasFDerivAt_newInfections p).sub (hasFDerivAt_transfers p)

/-- **`F` is entrywise nonnegative.** For `β, ε_a, ε_s, Λ, σ, φ₀ ≥ 0` and `μ > 0`.

Source: Buonomo, Della Marca, d'Onofrio and Groppi, J. Theor. Biol. 534 (2022), 110973,
Section 3; van den Driessche and Watmough, Math. Biosci. 180 (2002), Lemma 1. -/
theorem ngmF_nonneg {p : Params} (hβ : 0 ≤ p.β) (hεa : 0 ≤ p.εa) (hεs : 0 ≤ p.εs)
    (hΛ : 0 ≤ p.Λ) (hμ : 0 < p.μ) (hσ : 0 ≤ p.σ) (hφ₀ : 0 ≤ p.φ₀) (i j : Fin 3) :
    0 ≤ ngmF p i j := by
  have hS : 0 ≤ dfeSusceptible p := div_nonneg hΛ (by linarith)
  have hV : 0 ≤ dfeVaccinated p :=
    div_nonneg (mul_nonneg hΛ hφ₀) (mul_nonneg hμ.le (by linarith))
  have hpool : 0 ≤ dfeSusceptible p + p.σ * dfeVaccinated p := add_nonneg hS (mul_nonneg hσ hV)
  fin_cases i <;> fin_cases j
  exacts [le_rfl, mul_nonneg (mul_nonneg hβ hεa) hpool, mul_nonneg (mul_nonneg hβ hεs) hpool,
    le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl]

/-- The determinant `det (z - M)` of a lower-triangular real `3 × 3` matrix `M`, complexified,
is the product of `z - M i i` (`Matrix.det_of_isLowerTriangular`). -/
private theorem det_sub_lower (a b c d e f : ℝ) (z : ℂ) :
    (algebraMap ℂ (Matrix (Fin 3) (Fin 3) ℂ) z -
        (!![a, 0, 0; d, b, 0; e, f, c] : Matrix (Fin 3) (Fin 3) ℝ).map (algebraMap ℝ ℂ)).det =
      (z - a) * (z - b) * (z - c) := by
  rw [Matrix.det_of_isLowerTriangular _ fun i j hij => by
    have h : i < j := OrderDual.toDual_lt_toDual.mp hij
    fin_cases i <;> fin_cases j <;> simp_all [Matrix.algebraMap_matrix_apply], Fin.prod_univ_three]
  simp [Matrix.algebraMap_matrix_apply]

/-- The determinant `det (z - M)` of an upper-triangular real `3 × 3` matrix `M`, complexified,
is the product of `z - M i i` (`Matrix.det_of_isUpperTriangular`). -/
private theorem det_sub_upper (a b c d e f : ℝ) (z : ℂ) :
    (algebraMap ℂ (Matrix (Fin 3) (Fin 3) ℂ) z -
        (!![a, d, e; 0, b, f; 0, 0, c] : Matrix (Fin 3) (Fin 3) ℝ).map (algebraMap ℝ ℂ)).det =
      (z - a) * (z - b) * (z - c) := by
  rw [Matrix.det_of_isUpperTriangular fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp_all [Matrix.algebraMap_matrix_apply], Fin.prod_univ_three]
  simp [Matrix.algebraMap_matrix_apply]

/-- A complex number `z` is an eigenvalue of the complexification of `M` iff `det (z - M) = 0`. -/
private theorem mem_spectrum_iff_det {M : Matrix (Fin 3) (Fin 3) ℝ} {z w : ℂ}
    (h : (algebraMap ℂ (Matrix (Fin 3) (Fin 3) ℂ) z - M.map (algebraMap ℝ ℂ)).det = w) :
    z ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)) ↔ w = 0 := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, h]

/-- **`V` is a nonsingular M-matrix.** For `ρ, η, ν_a, ν_s, δ ≥ 0` and `μ > 0`, the
off-diagonal entries of `V` are `≤ 0` and its eigenvalues `ρ + μ`, `η + ν_a + μ`,
`ν_s + δ + μ` are positive.

Source: Buonomo, Della Marca, d'Onofrio and Groppi, J. Theor. Biol. 534 (2022), 110973,
Section 3; van den Driessche and Watmough, Math. Biosci. 180 (2002), Lemma 1. -/
theorem ngmV_isNonsingularMMatrix {p : Params} (hρ : 0 ≤ p.ρ) (hη : 0 ≤ p.η) (hνa : 0 ≤ p.νa)
    (hνs : 0 ≤ p.νs) (hδ : 0 ≤ p.δ) (hμ : 0 < p.μ) : (ngmV p).IsNonsingularMMatrix := by
  refine ⟨fun i j hij => ?_, fun z hz => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [ngmV, hρ, hη] at hij ⊢
  · have e : -ngmV p = !![-(p.ρ + p.μ), 0, 0; p.ρ, -(p.η + p.νa + p.μ), 0;
        0, p.η, -(p.νs + p.δ + p.μ)] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [ngmV]
    rw [e, mem_spectrum_iff_det (det_sub_lower _ _ _ _ _ _ z)] at hz
    rcases mul_eq_zero.1 hz with hz | hz
    · rcases mul_eq_zero.1 hz with hz | hz
      · rw [sub_eq_zero.1 hz]
        simp only [Complex.ofReal_re]
        linarith
      · rw [sub_eq_zero.1 hz]
        simp only [Complex.ofReal_re]
        linarith
    · rw [sub_eq_zero.1 hz]
      simp only [Complex.ofReal_re]
      linarith

/-! ### Reproduction numbers -/

/-- **Basic reproduction number.**
`R₀ = ρ β (ε_a (ν_s + δ + μ) + ε_s η) / ((ρ + μ) (η + ν_a + μ) (ν_s + δ + μ)) · Λ / μ`. For
`φ₀ = 0`, nonnegative parameters and `μ > 0` it is the spectral radius of the next-generation
matrix (`R0_ngmF_ngmV_of_rate_eq_zero`).

Source: Buonomo, Della Marca, d'Onofrio and Groppi, J. Theor. Biol. 534 (2022), 110973,
Section 3, Proposition 2, Eq. (8). -/
noncomputable def basicReproductionNumber (p : Params) : ℝ :=
  p.ρ * p.β * (p.εa * (p.νs + p.δ + p.μ) + p.εs * p.η) /
      ((p.ρ + p.μ) * (p.η + p.νa + p.μ) * (p.νs + p.δ + p.μ)) * (p.Λ / p.μ)

/-- **Control reproduction number.** `R_V = R₀ (μ + σ φ₀) / (μ + φ₀)`.

Source: Buonomo, Della Marca, d'Onofrio and Groppi, J. Theor. Biol. 534 (2022), 110973,
Section 3, Proposition 2, Eq. (9). -/
noncomputable def controlReproductionNumber (p : Params) : ℝ :=
  basicReproductionNumber p * (p.μ + p.σ * p.φ₀) / (p.μ + p.φ₀)

/-- **Vaccinated fraction at the disease-free equilibrium.** `p = V̄ / (S̄ + V̄)`.

Source: Buonomo, Della Marca, d'Onofrio and Groppi, J. Theor. Biol. 534 (2022), 110973,
Section 3, Eq. (10). -/
noncomputable def vaccinatedFraction (p : Params) : ℝ :=
  dfeVaccinated p / (dfeSusceptible p + dfeVaccinated p)

/-- **Critical vaccination rate.** `φ₀ᶜ = μ (R₀ - 1) / (1 - σ R₀)`.

Source: Buonomo, Della Marca, d'Onofrio and Groppi, J. Theor. Biol. 534 (2022), 110973,
Section 3, Proposition 5. -/
noncomputable def criticalVaccinationRate (p : Params) : ℝ :=
  p.μ * (basicReproductionNumber p - 1) / (1 - p.σ * basicReproductionNumber p)

/-- **Positivity of `R₀`.** For `Λ, μ, β, ρ, ε_a > 0` and `η, ν_a, ν_s, δ, ε_s ≥ 0`.

Source: Buonomo, Della Marca, d'Onofrio and Groppi, J. Theor. Biol. 534 (2022), 110973,
Section 3, Eq. (8). -/
theorem basicReproductionNumber_pos {p : Params} (hΛ : 0 < p.Λ) (hμ : 0 < p.μ) (hβ : 0 < p.β)
    (hρ : 0 < p.ρ) (hεa : 0 < p.εa) (hεs : 0 ≤ p.εs) (hη : 0 ≤ p.η) (hνa : 0 ≤ p.νa)
    (hνs : 0 ≤ p.νs) (hδ : 0 ≤ p.δ) : 0 < basicReproductionNumber p := by
  have h1 : 0 < p.ρ + p.μ := by linarith
  have h2 : 0 < p.η + p.νa + p.μ := by linarith
  have h3 : 0 < p.νs + p.δ + p.μ := by linarith
  have hnum : 0 < p.εa * (p.νs + p.δ + p.μ) + p.εs * p.η :=
    add_pos_of_pos_of_nonneg (mul_pos hεa h3) (mul_nonneg hεs hη)
  exact mul_pos (div_pos (mul_pos (mul_pos hρ hβ) hnum) (mul_pos (mul_pos h1 h2) h3))
    (div_pos hΛ hμ)

private theorem basicReproductionNumber_nonneg {p : Params} (hΛ : 0 ≤ p.Λ) (hμ : 0 < p.μ)
    (hβ : 0 ≤ p.β) (hρ : 0 ≤ p.ρ) (hεa : 0 ≤ p.εa) (hεs : 0 ≤ p.εs) (hη : 0 ≤ p.η)
    (hνa : 0 ≤ p.νa) (hνs : 0 ≤ p.νs) (hδ : 0 ≤ p.δ) : 0 ≤ basicReproductionNumber p := by
  have h1 : 0 < p.ρ + p.μ := by linarith
  have h2 : 0 < p.η + p.νa + p.μ := by linarith
  have h3 : 0 < p.νs + p.δ + p.μ := by linarith
  have hnum : 0 ≤ p.εa * (p.νs + p.δ + p.μ) + p.εs * p.η :=
    add_nonneg (mul_nonneg hεa h3.le) (mul_nonneg hεs hη)
  exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hρ hβ) hnum)
    (mul_pos (mul_pos h1 h2) h3).le) (div_nonneg hΛ hμ.le)

/-- `V⁻¹` for the lower-triangular transfer matrix `V`. -/
private theorem ngmV_inv {p : Params} (h1 : p.ρ + p.μ ≠ 0) (h2 : p.η + p.νa + p.μ ≠ 0)
    (h3 : p.νs + p.δ + p.μ ≠ 0) :
    (ngmV p)⁻¹ = !![1 / (p.ρ + p.μ), 0, 0;
      p.ρ / ((p.ρ + p.μ) * (p.η + p.νa + p.μ)), 1 / (p.η + p.νa + p.μ), 0;
      p.ρ * p.η / ((p.ρ + p.μ) * (p.η + p.νa + p.μ) * (p.νs + p.δ + p.μ)),
        p.η / ((p.η + p.νa + p.μ) * (p.νs + p.δ + p.μ)), 1 / (p.νs + p.δ + p.μ)] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ngmV, Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp <;> ring

/-- **`R_V` is the spectral radius of the next-generation matrix.** For
`β, ε_a, ε_s, ρ, η, ν_a, ν_s, δ, Λ, σ, φ₀ ≥ 0` and `μ > 0`, `ρ(F V⁻¹) = R_V`: every row of
`F V⁻¹` but the first vanishes, so its eigenvalues are its `(E, E)` entry `R_V` and `0`.

Source: Buonomo, Della Marca, d'Onofrio and Groppi, J. Theor. Biol. 534 (2022), 110973,
Section 3, Proposition 2, Eq. (9). -/
theorem R0_ngmF_ngmV {p : Params} (hβ : 0 ≤ p.β) (hεa : 0 ≤ p.εa) (hεs : 0 ≤ p.εs)
    (hρ : 0 ≤ p.ρ) (hη : 0 ≤ p.η) (hνa : 0 ≤ p.νa) (hνs : 0 ≤ p.νs) (hδ : 0 ≤ p.δ)
    (hΛ : 0 ≤ p.Λ) (hμ : 0 < p.μ) (hσ : 0 ≤ p.σ) (hφ₀ : 0 ≤ p.φ₀) :
    NextGenerationMatrix.R0 (ngmF p) (ngmV p) = controlReproductionNumber p := by
  have h1 : 0 < p.ρ + p.μ := by linarith
  have h2 : 0 < p.η + p.νa + p.μ := by linarith
  have h3 : 0 < p.νs + p.δ + p.μ := by linarith
  have hμφ : 0 < p.μ + p.φ₀ := by linarith
  set K := ngmF p * (ngmV p)⁻¹ with hKdef
  have hK00 : K 0 0 = controlReproductionNumber p := by
    rw [hKdef, ngmV_inv h1.ne' h2.ne' h3.ne']
    simp [ngmF, Matrix.mul_apply, Fin.sum_univ_three, controlReproductionNumber,
      basicReproductionNumber, dfeSusceptible, dfeVaccinated]
    field_simp
  have hrow : ∀ i : Fin 3, i ≠ 0 → ∀ j, K i j = 0 := by
    intro i hi j
    rw [hKdef, Matrix.mul_apply]
    fin_cases i
    · exact absurd rfl hi
    · simp [ngmF, Fin.sum_univ_three]
    · simp [ngmF, Fin.sum_univ_three]
  have hK : K = !![controlReproductionNumber p, K 0 1, K 0 2; 0, 0, 0; 0, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j
    exacts [hK00, rfl, rfl, hrow 1 (by decide) 0, hrow 1 (by decide) 1, hrow 1 (by decide) 2,
      hrow 2 (by decide) 0, hrow 2 (by decide) 1, hrow 2 (by decide) 2]
  have hR : 0 ≤ controlReproductionNumber p :=
    div_nonneg (mul_nonneg (basicReproductionNumber_nonneg hΛ hμ hβ hρ hεa hεs hη hνa hνs hδ)
      (by nlinarith)) hμφ.le
  have hspec : spectrum ℂ ((!![controlReproductionNumber p, K 0 1, K 0 2; 0, 0, 0; 0, 0, 0] :
      Matrix (Fin 3) (Fin 3) ℝ).map (algebraMap ℝ ℂ)) =
      {((controlReproductionNumber p : ℝ) : ℂ), 0} := by
    ext z
    rw [mem_spectrum_iff_det (det_sub_upper _ _ _ _ _ _ z)]
    simp only [Complex.ofReal_zero, sub_zero, Set.mem_insert_iff, Set.mem_singleton_iff,
      mul_eq_zero, sub_eq_zero]
    tauto
  rw [NextGenerationMatrix.R0, ← hKdef, hK, spectralRadius, quasispectrum_eq_spectrum_union_zero,
    hspec, Set.union_singleton, Set.insert_eq_of_mem (by simp), iSup_insert, iSup_singleton]
  simp [abs_of_nonneg hR]

/-- **Without vaccination `R_V = R₀`.** If `φ₀ = 0` and `μ ≠ 0`, then
`R_V = R₀ (μ + σ · 0) / (μ + 0) = R₀`.

Source: Buonomo, Della Marca, d'Onofrio and Groppi, J. Theor. Biol. 534 (2022), 110973,
Section 3, Proposition 2, Eqs. (8)–(9). -/
theorem controlReproductionNumber_of_rate_eq_zero {p : Params} (h0 : p.φ₀ = 0) (hμ : p.μ ≠ 0) :
    controlReproductionNumber p = basicReproductionNumber p := by
  rw [controlReproductionNumber, h0, mul_zero, add_zero, mul_div_assoc, div_self hμ, mul_one]

/-- **`R₀` is the spectral radius of the next-generation matrix without vaccination.** If
`φ₀ = 0`, then `ρ(F V⁻¹) = R₀` for `β, ε_a, ε_s, ρ, η, ν_a, ν_s, δ, Λ, σ ≥ 0` and `μ > 0`.

Source: Buonomo, Della Marca, d'Onofrio and Groppi, J. Theor. Biol. 534 (2022), 110973,
Section 3, Proposition 2, Eq. (8). -/
theorem R0_ngmF_ngmV_of_rate_eq_zero {p : Params} (h0 : p.φ₀ = 0) (hβ : 0 ≤ p.β)
    (hεa : 0 ≤ p.εa) (hεs : 0 ≤ p.εs) (hρ : 0 ≤ p.ρ) (hη : 0 ≤ p.η) (hνa : 0 ≤ p.νa)
    (hνs : 0 ≤ p.νs) (hδ : 0 ≤ p.δ) (hΛ : 0 ≤ p.Λ) (hμ : 0 < p.μ) (hσ : 0 ≤ p.σ) :
    NextGenerationMatrix.R0 (ngmF p) (ngmV p) = basicReproductionNumber p := by
  rw [R0_ngmF_ngmV hβ hεa hεs hρ hη hνa hνs hδ hΛ hμ hσ h0.ge,
    controlReproductionNumber_of_rate_eq_zero h0 hμ.ne']

/-- **Vaccinated fraction in closed form.** If `Λ, μ, μ + φ₀ ≠ 0`, then
`p = V̄ / (S̄ + V̄) = φ₀ / (μ + φ₀)`.

Source: Buonomo, Della Marca, d'Onofrio and Groppi, J. Theor. Biol. 534 (2022), 110973,
Section 3, Eq. (10). -/
theorem vaccinatedFraction_eq {p : Params} (hΛ : p.Λ ≠ 0) (hμ : p.μ ≠ 0)
    (hμφ : p.μ + p.φ₀ ≠ 0) : vaccinatedFraction p = p.φ₀ / (p.μ + p.φ₀) := by
  have hsum : dfeSusceptible p + dfeVaccinated p = p.Λ / p.μ := by
    rw [dfeSusceptible, dfeVaccinated]
    field_simp
  rw [vaccinatedFraction, hsum, dfeVaccinated]
  field_simp

/-- **`R_V` through the vaccinated fraction.** If `Λ, μ, μ + φ₀ ≠ 0`, then
`R_V = R₀ (1 - (1 - σ) p)` with `p = V̄ / (S̄ + V̄)`.

Source: Buonomo, Della Marca, d'Onofrio and Groppi, J. Theor. Biol. 534 (2022), 110973,
Section 3, Eq. (11). -/
theorem controlReproductionNumber_eq {p : Params} (hΛ : p.Λ ≠ 0) (hμ : p.μ ≠ 0)
    (hμφ : p.μ + p.φ₀ ≠ 0) :
    controlReproductionNumber p =
      basicReproductionNumber p * (1 - (1 - p.σ) * vaccinatedFraction p) := by
  rw [vaccinatedFraction_eq hΛ hμ hμφ, controlReproductionNumber]
  field_simp
  ring

/-- **`R_V` is a leaky-vaccine reproduction number.** If `Λ, μ, μ + φ₀ ≠ 0`, then `R_V` is
`SISVaccination.Rv R₀ 1 (1 - σ) p = R₀ / 1 · (1 - (1 - σ) p)`, the vaccinated reproduction
number with coverage `p = V̄ / (S̄ + V̄)` and efficacy `1 - σ`.

Source: Buonomo, Della Marca, d'Onofrio and Groppi, J. Theor. Biol. 534 (2022), 110973,
Section 3, Eq. (11). -/
theorem controlReproductionNumber_eq_Rv {p : Params} (hΛ : p.Λ ≠ 0) (hμ : p.μ ≠ 0)
    (hμφ : p.μ + p.φ₀ ≠ 0) :
    controlReproductionNumber p =
      SISVaccination.Rv (basicReproductionNumber p) 1 (1 - p.σ) (vaccinatedFraction p) := by
  rw [controlReproductionNumber_eq hΛ hμ hμφ, SISVaccination.Rv, div_one]

/-- **Vaccination does not raise the reproduction number.** If `R₀ ≥ 0`, `σ ≤ 1`, `μ > 0` and
`φ₀ ≥ 0`, then `R_V ≤ R₀`.

Source: Buonomo, Della Marca, d'Onofrio and Groppi, J. Theor. Biol. 534 (2022), 110973,
Section 3 (remark after Eq. (11)). -/
theorem controlReproductionNumber_le {p : Params} (hR : 0 ≤ basicReproductionNumber p)
    (hσ : p.σ ≤ 1) (hμ : 0 < p.μ) (hφ₀ : 0 ≤ p.φ₀) :
    controlReproductionNumber p ≤ basicReproductionNumber p := by
  have hμφ : 0 < p.μ + p.φ₀ := by linarith
  rw [controlReproductionNumber, mul_div_assoc]
  refine mul_le_of_le_one_right hR ?_
  rw [div_le_one hμφ]
  nlinarith

/-- **An imperfect vaccine strictly lowers the reproduction number.** If `R₀ > 0`, `σ < 1`,
`μ > 0` and `φ₀ > 0`, then `R_V < R₀`.

Source: Buonomo, Della Marca, d'Onofrio and Groppi, J. Theor. Biol. 534 (2022), 110973,
Section 3 (remark after Eq. (11)). -/
theorem controlReproductionNumber_lt {p : Params} (hR : 0 < basicReproductionNumber p)
    (hσ : p.σ < 1) (hμ : 0 < p.μ) (hφ₀ : 0 < p.φ₀) :
    controlReproductionNumber p < basicReproductionNumber p := by
  have hμφ : 0 < p.μ + p.φ₀ := by linarith
  rw [controlReproductionNumber, mul_div_assoc]
  refine mul_lt_of_lt_one_right hR ?_
  rw [div_lt_one hμφ]
  nlinarith

/-- **Equality case of `R_V ≤ R₀`.** If `R₀ ≠ 0`, `μ > 0` and `φ₀ ≥ 0`, then `R_V = R₀` iff
`φ₀ = 0` or `σ = 1`.

Source: Buonomo, Della Marca, d'Onofrio and Groppi, J. Theor. Biol. 534 (2022), 110973,
Section 3 (remark after Eq. (11)). -/
theorem controlReproductionNumber_eq_iff {p : Params} (hR : basicReproductionNumber p ≠ 0)
    (hμ : 0 < p.μ) (hφ₀ : 0 ≤ p.φ₀) :
    controlReproductionNumber p = basicReproductionNumber p ↔ p.φ₀ = 0 ∨ p.σ = 1 := by
  have hμφ : 0 < p.μ + p.φ₀ := by linarith
  rw [controlReproductionNumber, mul_div_assoc, mul_eq_left₀ hR, div_eq_one_iff_eq hμφ.ne']
  constructor
  · intro h
    have h' : (p.σ - 1) * p.φ₀ = 0 := by linarith
    rcases mul_eq_zero.1 h' with h1 | h1
    · exact Or.inr (by linarith)
    · exact Or.inl h1
  · rintro (h | h) <;> simp [h]

/-! ### Critical vaccination (Proposition 5) -/

/-- **Critical vaccination rate threshold.** If `R₀ > 0`, `σ < 1 / R₀`,
`μ > 0` and `φ₀ ≥ 0`, then `R_V < 1` iff `φ₀ > φ₀ᶜ = μ (R₀ - 1) / (1 - σ R₀)`.

Source: Buonomo, Della Marca, d'Onofrio and Groppi, J. Theor. Biol. 534 (2022), 110973,
Section 3, Proposition 5. -/
theorem controlReproductionNumber_lt_one_iff {p : Params} (hR : 0 < basicReproductionNumber p)
    (hσ : p.σ < 1 / basicReproductionNumber p) (hμ : 0 < p.μ) (hφ₀ : 0 ≤ p.φ₀) :
    controlReproductionNumber p < 1 ↔ criticalVaccinationRate p < p.φ₀ := by
  have hμφ : 0 < p.μ + p.φ₀ := by linarith
  have hσR : 0 < 1 - p.σ * basicReproductionNumber p := by
    rw [lt_div_iff₀ hR] at hσ
    linarith
  rw [controlReproductionNumber, div_lt_one hμφ, criticalVaccinationRate, div_lt_iff₀ hσR]
  constructor <;> intro h <;> nlinarith

/-- **No constant vaccination rate suffices when `σ ≥ 1 / R₀`.** If `R₀ > 0`, `σ < 1`,
`σ ≥ 1 / R₀`, `μ > 0` and `φ₀ ≥ 0`, then `R₀ > 1` and `R_V > 1`.

Source: Buonomo, Della Marca, d'Onofrio and Groppi, J. Theor. Biol. 534 (2022), 110973,
Section 3, Proposition 5. -/
theorem one_lt_of_inv_basicReproductionNumber_le {p : Params}
    (hR : 0 < basicReproductionNumber p) (hσ1 : p.σ < 1)
    (hσ : 1 / basicReproductionNumber p ≤ p.σ) (hμ : 0 < p.μ) (hφ₀ : 0 ≤ p.φ₀) :
    1 < basicReproductionNumber p ∧ 1 < controlReproductionNumber p := by
  have hμφ : 0 < p.μ + p.φ₀ := by linarith
  have hσR : 1 ≤ p.σ * basicReproductionNumber p := by
    rwa [div_le_iff₀ hR] at hσ
  have hR1 : 1 < basicReproductionNumber p := by
    nlinarith [mul_lt_mul_of_pos_right hσ1 hR]
  refine ⟨hR1, ?_⟩
  rw [controlReproductionNumber, one_lt_div hμφ]
  nlinarith [mul_le_mul_of_nonneg_right hσR hφ₀]

/-- **Vaccination below the critical rate.** If `R₀ ≥ 0`, `σ ≤ 1`, `μ > 0` and
`0 ≤ φ₀ < φ₀ᶜ`, then `R_V > 1`.

Source: Buonomo, Della Marca, d'Onofrio and Groppi, J. Theor. Biol. 534 (2022), 110973,
Section 3, Proposition 5. -/
theorem one_lt_controlReproductionNumber_of_lt_criticalVaccinationRate {p : Params}
    (hR : 0 ≤ basicReproductionNumber p) (hσ : p.σ ≤ 1) (hμ : 0 < p.μ) (hφ₀ : 0 ≤ p.φ₀)
    (h : p.φ₀ < criticalVaccinationRate p) : 1 < controlReproductionNumber p := by
  have hμφ : 0 < p.μ + p.φ₀ := by linarith
  have hc : 0 < criticalVaccinationRate p := lt_of_le_of_lt hφ₀ h
  rw [criticalVaccinationRate] at hc h
  rcases div_pos_iff.1 hc with ⟨hn, hd⟩ | ⟨hn, hd⟩
  · rw [lt_div_iff₀ hd] at h
    rw [controlReproductionNumber, one_lt_div hμφ]
    nlinarith
  · have hR1 : basicReproductionNumber p < 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hσ hR]

/-- **Critical vaccinated fraction.** If `R₀ > 0`, `σ < 1`, `Λ ≠ 0`, `μ > 0` and `φ₀ ≥ 0`, then
`R_V < 1` iff `p > p_c`, where `p = V̄ / (S̄ + V̄)` and
`p_c = SISVaccination.criticalCoverage R₀ 1 (1 - σ) = (1 - 1 / R₀) / (1 - σ)`.

Source: Buonomo, Della Marca, d'Onofrio and Groppi, J. Theor. Biol. 534 (2022), 110973,
Section 3 (the display for `p_c` after Proposition 5). -/
theorem controlReproductionNumber_lt_one_iff_criticalCoverage_lt {p : Params}
    (hR : 0 < basicReproductionNumber p) (hσ : p.σ < 1) (hΛ : p.Λ ≠ 0) (hμ : 0 < p.μ)
    (hφ₀ : 0 ≤ p.φ₀) :
    controlReproductionNumber p < 1 ↔
      SISVaccination.criticalCoverage (basicReproductionNumber p) 1 (1 - p.σ) <
        vaccinatedFraction p := by
  rw [controlReproductionNumber_eq_Rv hΛ hμ.ne' (by linarith)]
  exact SISVaccination.Rv_lt_one_iff hR one_pos (sub_pos.2 hσ)

/-! ### Linearized threshold of the infected block -/

/-- **Linearized threshold, stable side.** For `β, ε_a, ε_s, ρ, η, ν_a, ν_s, δ, Λ, σ, φ₀ ≥ 0`
and `μ > 0`, every eigenvalue of the infected-block Jacobian `F - V` has negative real part iff
`R_V < 1` (`NextGenerationMatrix.isHurwitz_sub_iff_R0_lt_one` with `R0_ngmF_ngmV`).

Source: Buonomo, Della Marca, d'Onofrio and Groppi, J. Theor. Biol. 534 (2022), 110973,
Section 3, Proposition 3 via van den Driessche and Watmough, Math. Biosci. 180 (2002),
Theorem 2. -/
theorem isHurwitz_iff {p : Params} (hβ : 0 ≤ p.β) (hεa : 0 ≤ p.εa) (hεs : 0 ≤ p.εs)
    (hρ : 0 ≤ p.ρ) (hη : 0 ≤ p.η) (hνa : 0 ≤ p.νa) (hνs : 0 ≤ p.νs) (hδ : 0 ≤ p.δ)
    (hΛ : 0 ≤ p.Λ) (hμ : 0 < p.μ) (hσ : 0 ≤ p.σ) (hφ₀ : 0 ≤ p.φ₀) :
    (ngmF p - ngmV p).IsHurwitz ↔ controlReproductionNumber p < 1 := by
  rw [NextGenerationMatrix.isHurwitz_sub_iff_R0_lt_one (ngmF_nonneg hβ hεa hεs hΛ hμ hσ hφ₀)
    (ngmV_isNonsingularMMatrix hρ hη hνa hνs hδ hμ),
    R0_ngmF_ngmV hβ hεa hεs hρ hη hνa hνs hδ hΛ hμ hσ hφ₀]

/-- **Linearized threshold, unstable side.** For `β, ε_a, ε_s, ρ, η, ν_a, ν_s, δ, Λ, σ, φ₀ ≥ 0`
and `μ > 0`, `F - V` has an eigenvalue with positive real part iff `R_V > 1`
(`NextGenerationMatrix.exists_re_pos_iff_one_lt_R0` with `R0_ngmF_ngmV`).

Source: Buonomo, Della Marca, d'Onofrio and Groppi, J. Theor. Biol. 534 (2022), 110973,
Section 3, Proposition 3 via van den Driessche and Watmough, Math. Biosci. 180 (2002),
Theorem 2. -/
theorem exists_re_pos_iff {p : Params} (hβ : 0 ≤ p.β) (hεa : 0 ≤ p.εa) (hεs : 0 ≤ p.εs)
    (hρ : 0 ≤ p.ρ) (hη : 0 ≤ p.η) (hνa : 0 ≤ p.νa) (hνs : 0 ≤ p.νs) (hδ : 0 ≤ p.δ)
    (hΛ : 0 ≤ p.Λ) (hμ : 0 < p.μ) (hσ : 0 ≤ p.σ) (hφ₀ : 0 ≤ p.φ₀) :
    (∃ z ∈ spectrum ℂ ((ngmF p - ngmV p).map (algebraMap ℝ ℂ)), 0 < z.re) ↔
      1 < controlReproductionNumber p := by
  rw [NextGenerationMatrix.exists_re_pos_iff_one_lt_R0 (ngmF_nonneg hβ hεa hεs hΛ hμ hσ hφ₀)
    (ngmV_isNonsingularMMatrix hρ hη hνa hνs hδ hμ),
    R0_ngmF_ngmV hβ hεa hεs hρ hη hνa hνs hδ hΛ hμ hσ hφ₀]

end Domains.Biology.Epidemiology.InformationVaccinationAsymptomatic
