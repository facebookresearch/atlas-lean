/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.CovidTuberculosisVaccination

/-!
# Threshold statements for leaky vaccination in the COVID–tuberculosis model

These statements follow Ojo, Peter, Goufo and Nisar, *A mathematical model for the
co-dynamics of COVID-19 and tuberculosis*, Mathematics and Computers in Simulation
207 (2023), 499–520, doi:10.1016/j.matcom.2023.01.014, PMCID PMC9850643.

The stability thresholds are strict: no instability claim is made at `controlR0 = 1`.
The source's (13) prints a denominator `ϑ` in the critical-coverage formula; solving
`controlR0 = unvaccinatedR0 * (1 - ε * coverage)` gives the efficacy denominator `ε`.
These are local thresholds, not a claim of global elimination when backward bifurcation
permits endemic equilibria. The endemic polynomial includes the `k₇` factor that the
source omits from its constant coefficient in (17).
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.CovidTuberculosisVaccinationWanted

open Filter Topology Matrix
open Domains.Biology.Epidemiology.CovidTuberculosisVaccination

/-- Assume the COVID-19 parameters satisfy `Params.Valid`.
The COVID-19-free state (7) is feasible, is an equilibrium of (5), and has
population `π / μ`. Every equilibrium with exposed, infectious and recovered entries
all zero equals this state.

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, Section 3.1.2, (5) and (7). -/
theorem_wanted diseaseFreeEquilibrium {p : Params} (hp : p.Valid) :
    dfe p ∈ feasible p ∧ field p (dfe p) = 0 ∧ (∑ i, dfe p i) = p.π / p.μ ∧
    ∀ x : State, x 2 = 0 → x 3 = 0 → x 4 = 0 → x 5 = 0 →
      field p x = 0 → x = dfe p

/-- Assume the COVID-19 parameters satisfy `Params.Valid`.
Positive invariance and unique forward solutions in the population simplex.
The positive-population condition excludes the singular denominator of incidence.
This formulation also permits initial susceptible population zero.

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, Section 3.1.1 and Theorem 1.
The source does not prove this precise existence-and-uniqueness statement at all the
endpoints allowed here; its Theorem 1 assumes positive initial susceptible population. -/
theorem_wanted exists_unique_solution {p : Params} (hp : p.Valid) {x₀ : State}
    (hx₀ : x₀ ∈ feasible p) :
    ∃ x : ℝ → State, x 0 = x₀ ∧ IsSolution p x ∧ (∀ t, 0 ≤ t → x t ∈ feasible p) ∧
      ∀ y : ℝ → State, IsSolution p y → y 0 = x₀ → ∀ t, 0 ≤ t → y t = x t

/-- Assume the COVID-19 parameters satisfy `Params.Valid`.
The next-generation spectral radius is (8), and its vaccination factor is
`1 - ε * coverage`. Coverage equals the vaccinated fraction `V* / N*`, lies in
`[0, 1)`, and the control reproduction number is at most the unvaccinated number.

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, (7)–(9) and the second
identity in (12), with the vaccinated fraction defined immediately before (12).
The coverage bounds also follow from (7) under the parameter assumptions. -/
theorem_wanted reproductionNumber {p : Params} (hp : p.Valid) :
    spectralR0 p = controlR0 p ∧
    controlR0 p = unvaccinatedR0 p * (1 - p.ε * coverage p) ∧
    coverage p = dfe p 1 / (∑ i, dfe p i) ∧
    0 ≤ coverage p ∧ coverage p < 1 ∧ controlR0 p ≤ unvaccinatedR0 p

/-- Assume the COVID-19 parameters satisfy `Params.Valid`.
The strictly subcritical disease-free state is stable and attracts sufficiently
nearby forward solutions within the feasible region.

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, Theorem 2, strict
subcritical case, and the next-generation threshold theorem cited there. -/
theorem_wanted dfe_locallyAsymptoticallyStable {p : Params} (hp : p.Valid)
    (hR : controlR0 p < 1) :
    (∀ η > 0, ∃ δ > 0, ∀ x : ℝ → State, IsSolution p x → x 0 ∈ feasible p →
      ‖x 0 - dfe p‖ < δ → ∀ t, 0 ≤ t → ‖x t - dfe p‖ < η) ∧
    ∃ δ > 0, ∀ x : ℝ → State, IsSolution p x → x 0 ∈ feasible p →
      ‖x 0 - dfe p‖ < δ → Tendsto x atTop (𝓝 (dfe p))

/-- Assume the COVID-19 parameters satisfy `Params.Valid`.
The disease-free state is unstable when the reproduction number is strictly
supercritical. The witnesses are solutions starting in the feasible region.

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, Theorem 2, strict
supercritical case, and the next-generation threshold theorem cited there. -/
theorem_wanted dfe_unstable {p : Params} (hp : p.Valid) (hR : 1 < controlR0 p) :
    ∃ η > 0, ∀ δ > 0, ∃ x : ℝ → State, IsSolution p x ∧ x 0 ∈ feasible p ∧
      ‖x 0 - dfe p‖ < δ ∧ ∃ t, 0 ≤ t ∧ η ≤ ‖x t - dfe p‖

/-- Assume the COVID-19 parameters satisfy `Params.Valid`.
Critical coverage is an exact criterion for a strictly subcritical reproduction
number when the unvaccinated number exceeds one. The efficacy inequality is
necessary for attaining that threshold, not a global elimination theorem.

Source: derived from the second identity in (12) of Ojo et al. (2023),
doi:10.1016/j.matcom.2023.01.014, and (13) with efficacy in the denominator.
The source does not prove the necessary efficacy bound in this form; it follows by
combining the linear threshold identity with coverage at most one. -/
theorem_wanted coverageThreshold {p : Params} (hp : p.Valid)
    (hR : 1 < unvaccinatedR0 p) :
    (controlR0 p < 1 ↔ criticalCoverage p < coverage p) ∧
    (controlR0 p < 1 → 1 - 1 / unvaccinatedR0 p ≤ p.ε)

/-- Assume the COVID-19 parameters satisfy `Params.Valid`.
The leading coefficient of the endemic quadratic is strictly positive.

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, (17) and Section 3.1.4.
The positivity follows from the displayed coefficient under the admissible rates. -/
theorem_wanted endemicLeadingCoefficient_pos {p : Params} (hp : p.Valid) : 0 < m2 p

/-- Assume the COVID-19 parameters satisfy `Params.Valid`.
Endemic equilibria are in one-to-one correspondence with the positive roots
of the force-of-infection polynomial. The constant term includes `k₇`, required
by eliminating the steady states of (5) with the other coefficients of (17).

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, (5), (14)–(17). -/
theorem_wanted endemicEquilibria_positiveRoots {p : Params} (hp : p.Valid) :
    (∀ x, IsEndemic p x → endemicPolynomial p (force p x) = 0) ∧
    ∀ l, 0 < l → endemicPolynomial p l = 0 →
      ∃! x, IsEndemic p x ∧ force p x = l

/-- Assume the COVID-19 parameters satisfy `Params.Valid`.
A unique endemic equilibrium above the threshold; two below it when the
linear coefficient is negative and the discriminant is positive. The polynomial
uses the corrected constant from (5), not the printed constant of (17).

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, Theorem 4, cases (i) and (iii). -/
theorem_wanted endemicEquilibria_thresholds {p : Params} (hp : p.Valid) :
    (1 < controlR0 p → ∃! x, IsEndemic p x) ∧
    (controlR0 p < 1 → m1 p < 0 → 0 < discriminant p →
      ∃ x y, IsEndemic p x ∧ IsEndemic p y ∧ x ≠ y ∧
        ∀ z, IsEndemic p z → z = x ∨ z = y)

/-- Assume the tuberculosis parameters satisfy `TBParams.Valid`.
The tuberculosis next-generation matrix uses the latent exit rate of (19),
and its spectral radius is the corrected counterpart of (21).

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, (19), (21) and the `k₈`
used in the proof of Theorem 6. -/
theorem_wanted tuberculosisReproductionNumber {p : TBParams} (hp : p.Valid) :
    (spectralRadius ℂ
      ((!![(0 : ℝ), p.β; 0, 0] *
        (!![p.σ + p.μ + p.γL, (0 : ℝ); -p.σ, p.μ + p.δ + p.γA])⁻¹).map
          (algebraMap ℝ ℂ))).toReal = tbR0 p

/-- Assume the tuberculosis parameters satisfy `TBParams.Valid`.
The tuberculosis-free state (20) is an equilibrium of (19). On the feasible
region it is locally asymptotically stable for `tbR0 < 1` and unstable for `tbR0 > 1`.
No conclusion at equality is included.

Source: Ojo et al. (2023), doi:10.1016/j.matcom.2023.01.014, (19)–(21) and Theorem 6,
with the latent exit rate corrected to the one in (19). -/
theorem_wanted tuberculosisThresholds {p : TBParams} (hp : p.Valid) :
    tbField p (tbDfe p) = 0 ∧
    (tbR0 p < 1 →
      (∀ η > 0, ∃ δ > 0, ∀ x : ℝ → TBState, TBIsSolution p x → x 0 ∈ tbFeasible p →
        ‖x 0 - tbDfe p‖ < δ → ∀ t, 0 ≤ t → ‖x t - tbDfe p‖ < η) ∧
      ∃ δ > 0, ∀ x : ℝ → TBState, TBIsSolution p x → x 0 ∈ tbFeasible p →
        ‖x 0 - tbDfe p‖ < δ → Tendsto x atTop (𝓝 (tbDfe p))) ∧
    (1 < tbR0 p → ∃ η > 0, ∀ δ > 0, ∃ x : ℝ → TBState,
      TBIsSolution p x ∧ x 0 ∈ tbFeasible p ∧ ‖x 0 - tbDfe p‖ < δ ∧
        ∃ t, 0 ≤ t ∧ η ≤ ‖x t - tbDfe p‖)

end WantedExt.Biology.Epidemiology.CovidTuberculosisVaccinationWanted
