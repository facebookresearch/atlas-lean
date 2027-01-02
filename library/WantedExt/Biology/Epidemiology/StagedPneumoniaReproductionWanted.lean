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

/-!
# Reproduction number and forward bifurcation of the staged pneumonia model

The state order is `S, E, I₁, I₂, R` (susceptible, exposed, first-stage infective, second-stage
infective, recovered), and the infected block of the next-generation matrices has order
`E, I₁, I₂`. The equations are the model (1a)–(1e) of Aldila et al. (2023), Section 2.1, with
standard incidence `S (β₁ I₁ + β₂ I₂) / N`, treatment coverage `u` of the first stage with
treatment rate `δ` and success probability `p`, untreated progression `ξ`, recovery `γ` and
extra death `ε` in the second stage, and waning immunity `η`.

All parameters are positive except `u` and `p`, which lie in `[0, 1]` (`Params.Admissible`).
Incidence is interpreted only at positive total population, so every solution clause starts in
`Params.Feasible`, the nonnegative orthant with `N > 0`. The invariance, boundedness, stability
and attraction clauses speak about forward integral curves that are given, and do not assert that
such curves exist; the instability clause for `R₀ > 1` does assert that, arbitrarily close to the
pneumonia-free equilibrium, a feasible initial state has a solution on a finite time interval that
stays feasible and leaves a fixed neighbourhood. An endemic equilibrium is an equilibrium in
`Params.Feasible` other than the pneumonia-free equilibrium.

What the source proves and what is derived from it (numbers as in the article, PMC10375561):
Theorem 1 (Section 2.2) is the nonnegativity of solutions and Theorem 2 (Section 2.2) their
boundedness; `R₀` is given by equation (3) of Section 3.1, which is not a theorem there; Theorem 3
(Section 3.3) states local asymptotic stability of the pneumonia-free equilibrium when `R₀ < 1` and
an additional Routh–Hurwitz coefficient condition `a₂ a₁ > a₀` holds, and instability otherwise;
Theorem 4 (Section 3.4) applies the Castillo-Chavez–Song method and gives a forward bifurcation and
a positive, locally asymptotically stable endemic equilibrium near `R₀ = 1`. Stability for every
`R₀ < 1` without the extra condition, and instability for `R₀ > 1`, follow from Theorem 2 of van den
Driessche and Watmough (2002); the source does not prove this broader form. The monotonicity of
`R₀` in the treatment success probability `p` is not proved in the source (Section 4.3 only plots
it): it is read off the formula for `R₂`, in which `p` enters only through `(1 - p) u δ`. The
absence of endemic equilibria for every `R₀ ≤ 1` and the uniqueness of the endemic equilibrium are
derived from the equilibrium equations (at an endemic equilibrium `S / N = 1 / R₀` and `E > 0`), and
are stronger than the local statement of the source and the page, which only exclude endemic
equilibria near the bifurcation point.

Source: D. Aldila et al., "Optimal control of pneumonia transmission model with seasonal factor:
Learning from Jakarta incidence data", *Heliyon* 9 (2023), e18096, Section 2.1 (equations
(1a)–(1e)), Section 2.2 (Theorems 1 and 2), Section 3.1 (equation (3)), Section 3.3
(Theorem 3) and Section 3.4 (Theorem 4), <https://doi.org/10.1016/j.heliyon.2023.e18096>.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.StagedPneumoniaReproductionWanted

open Filter Set Topology

/-- **Parameters of the staged pneumonia model**, with no sign assumptions: recruitment `Λ`,
natural death `μ`, transmission rates `β₁, β₂` from the first and second infective stage, latency
exit rate `α`, treatment coverage `u` of the first stage with treatment rate `δ` and success
probability `p`, untreated progression rate `ξ` from the first to the second stage, recovery rate
`γ` and extra death rate `ε` in the second stage, and waning-immunity rate `η`. -/
structure Params where
  /-- Recruitment rate `Λ`. -/
  Λ : ℝ
  /-- Natural death rate `μ`. -/
  μ : ℝ
  /-- Transmission rate `β₁` from the first-stage infectives `I₁`. -/
  β₁ : ℝ
  /-- Transmission rate `β₂` from the second-stage infectives `I₂`. -/
  β₂ : ℝ
  /-- Rate `α` at which exposed individuals become first-stage infective. -/
  α : ℝ
  /-- Treatment coverage `u` of the first-stage infectives. -/
  u : ℝ
  /-- Treatment rate `δ` of the covered first-stage infectives. -/
  δ : ℝ
  /-- Success probability `p` of the treatment. -/
  p : ℝ
  /-- Untreated progression rate `ξ` from `I₁` to `I₂`. -/
  ξ : ℝ
  /-- Recovery rate `γ` of the second-stage infectives. -/
  γ : ℝ
  /-- Extra death rate `ε` of the second-stage infectives. -/
  ε : ℝ
  /-- Rate `η` at which recovered individuals lose immunity. -/
  η : ℝ

namespace Params

/-- Parameter restrictions used here: all parameters are positive except the treatment coverage
`u` and the treatment success probability `p`, which lie in `[0, 1]`. Positivity outside the two
probability bounds is an added assumption. -/
structure Admissible (P : Params) : Prop where
  Λ_pos : 0 < P.Λ
  μ_pos : 0 < P.μ
  β₁_pos : 0 < P.β₁
  β₂_pos : 0 < P.β₂
  α_pos : 0 < P.α
  u_nonneg : 0 ≤ P.u
  u_le_one : P.u ≤ 1
  δ_pos : 0 < P.δ
  p_nonneg : 0 ≤ P.p
  p_le_one : P.p ≤ 1
  ξ_pos : 0 < P.ξ
  γ_pos : 0 < P.γ
  ε_pos : 0 < P.ε
  η_pos : 0 < P.η

/-- The exit rate `k₁ = u δ + (1 - u) ξ + μ` from the first infective stage. -/
def k₁ (P : Params) : ℝ := P.u * P.δ + (1 - P.u) * P.ξ + P.μ

/-- The exit rate `k₂ = μ + γ + ε` from the second infective stage. -/
def k₂ (P : Params) : ℝ := P.μ + P.γ + P.ε

/-- The progression rate `(1 - p) u δ + (1 - u) ξ` from the first to the second infective stage:
untreated progression plus the failed treatments. -/
def progression (P : Params) : ℝ := (1 - P.p) * P.u * P.δ + (1 - P.u) * P.ξ

/-- Standard incidence `S (β₁ I₁ + β₂ I₂) / N` of the state `x = (S, E, I₁, I₂, R)`, with
`N = S + E + I₁ + I₂ + R`. -/
noncomputable def incidence (P : Params) (x : Fin 5 → ℝ) : ℝ :=
  x 0 * (P.β₁ * x 2 + P.β₂ * x 3) / ∑ i, x i

/-- **Vector field of the staged pneumonia model.** For the state `x = (S, E, I₁, I₂, R)`
(`x 0 = S`, `x 1 = E`, `x 2 = I₁`, `x 3 = I₂`, `x 4 = R`), the right-hand side of

`S' = Λ - S (β₁ I₁ + β₂ I₂) / N + η R - μ S`, `E' = S (β₁ I₁ + β₂ I₂) / N - (μ + α) E`,
`I₁' = α E - (u δ + (1 - u) ξ + μ) I₁`,
`I₂' = ((1 - p) u δ + (1 - u) ξ) I₁ - (μ + γ + ε) I₂`,
`R' = p u δ I₁ + γ I₂ - (μ + η) R`,

the source's equations (1a)–(1e). -/
noncomputable def field (P : Params) (x : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![P.Λ - P.incidence x + P.η * x 4 - P.μ * x 0,
    P.incidence x - (P.μ + P.α) * x 1,
    P.α * x 1 - P.k₁ * x 2,
    P.progression * x 2 - P.k₂ * x 3,
    P.p * P.u * P.δ * x 2 + P.γ * x 3 - (P.μ + P.η) * x 4]

/-- The new-infection matrix `F`. For admissible `P` it is the Jacobian of the new infections in
`(E, I₁, I₂)` at the pneumonia-free equilibrium. New infections enter only `E`, and `S / N = 1`
there, so only the first row `(0, β₁, β₂)` is nonzero. -/
def newInfectionMatrix (P : Params) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, P.β₁, P.β₂;
    0, 0, 0;
    0, 0, 0]

/-- The transfer matrix `V`: the Jacobian of the other transfers in `(E, I₁, I₂)`, with the exit
rates on the diagonal and the progression rates negated below it. -/
def transferMatrix (P : Params) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![P.μ + P.α, 0, 0;
    -P.α, P.k₁, 0;
    0, -P.progression, P.k₂]

/-- **Basic reproduction number** `R₀ = ρ(F V⁻¹)`, the library's `NextGenerationMatrix.R0` of the
new-infection and transfer matrices. -/
noncomputable def R0 (P : Params) : ℝ :=
  MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0 P.newInfectionMatrix P.transferMatrix

/-- The secondary infections `R₁ = β₁ α / ((α + μ) k₁)` produced while in the first stage. -/
noncomputable def R₁ (P : Params) : ℝ := P.β₁ * P.α / ((P.α + P.μ) * P.k₁)

/-- The secondary infections `R₂ = β₂ α ((1 - p) u δ + (1 - u) ξ) / ((α + μ) k₁ k₂)` produced
while in the second stage. -/
noncomputable def R₂ (P : Params) : ℝ :=
  P.β₂ * P.α * P.progression / ((P.α + P.μ) * P.k₁ * P.k₂)

/-- The state `(Λ / μ, 0, 0, 0, 0)`. For admissible `P` it is the pneumonia-free equilibrium. -/
noncomputable def diseaseFree (P : Params) : Fin 5 → ℝ := ![P.Λ / P.μ, 0, 0, 0, 0]

/-- The epidemiological state space: nonnegative compartments with positive total population. -/
def Feasible : Set (Fin 5 → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ 0 < ∑ i, x i}

/-- An **endemic equilibrium**: an equilibrium of the vector field in `Feasible` other than the
pneumonia-free equilibrium. -/
def IsEndemicEquilibrium (P : Params) (x : Fin 5 → ℝ) : Prop :=
  x ∈ Feasible ∧ P.field x = 0 ∧ x ≠ P.diseaseFree

/-- `x` is **locally asymptotically stable** relative to `Feasible`: forward integral curves
starting in `Feasible` close enough to `x` stay arbitrarily close to it, and converge to it. -/
def IsLocallyAsymptoticallyStable (P : Params) (x : Fin 5 → ℝ) : Prop :=
  (∀ r > 0, ∃ s > 0, ∀ y : ℝ → Fin 5 → ℝ,
    IsIntegralCurveOn y (fun _ => P.field) (Ici 0) → y 0 ∈ Feasible → dist (y 0) x < s →
      ∀ t, 0 ≤ t → dist (y t) x < r) ∧
  ∃ s > 0, ∀ y : ℝ → Fin 5 → ℝ,
    IsIntegralCurveOn y (fun _ => P.field) (Ici 0) → y 0 ∈ Feasible → dist (y 0) x < s →
      Tendsto y atTop (𝓝 x)

end Params

open Params

/-- **Reproduction number and forward bifurcation of the staged pneumonia model.** For admissible
parameters:

1. The nonnegative orthant with positive population is forward invariant, and every solution
   enters `{N ≤ Λ / μ + σ}` for every `σ > 0`: the forward integral curves starting in `Feasible`
   stay in `Feasible` and `N(t) ≤ Λ / μ + σ` eventually.
2. The next-generation reproduction number is `R₀ = R₁ + R₂`
   (`R₁ = β₁ α / ((α + μ) k₁)`, `R₂ = β₂ α ((1 - p) u δ + (1 - u) ξ) / ((α + μ) k₁ k₂)`,
   `k₁ = u δ + (1 - u) ξ + μ`, `k₂ = μ + γ + ε`).
3. The pneumonia-free equilibrium is locally asymptotically stable if `R₀ < 1` and unstable if
   `R₀ > 1` (the source's Theorem 3 assumes the extra Routh–Hurwitz condition `a₂ a₁ > a₀` for
   stability; the form without it follows from van den Driessche and Watmough (2002), Theorem 2):
   for `R₀ > 1` there is `r > 0` such that arbitrarily close feasible initial states
   have a finite solution segment inside `Feasible` that reaches distance at least `r` from it.
4. One-sided equilibrium statement varying only `β₂`, a forward crossing when `progression > 0`;
   when `u = p = 1`, `R₀` does not depend on `β₂` and the supercritical premise is vacuous. No
   endemic equilibrium exists for `R₀ ≤ 1`, whatever the parameters (backward bifurcation does not
   occur; this global form is derived, the source shows it near `R₀ = 1`), and if `R₀ = 1`
   then, for `β₂` in a neighbourhood of its value, every admissible parameter set with
   `R₀ > 1` has exactly one endemic equilibrium, and it has positive entries and is locally
   asymptotically stable.
5. `R₀` is nonincreasing in the treatment success probability `p`, and strictly decreasing
   when `β₂ u δ > 0` (derived from the formula for `R₂`; the source only plots it).
6. The pneumonia-free equilibrium is an equilibrium of the vector field.

Source: Aldila et al. (2023), Section 2.1 (equations (1a)–(1e)), Section 3.1 (equation (3)),
Section 3.3 (Theorem 3), Section 3.4 (Theorem 4), <https://doi.org/10.1016/j.heliyon.2023.e18096>;
item 1 extends Section 2.2, Theorems 1 and 2, from initially positive susceptible population to
positive total population. Derived from the model and not stated there: the form of
item 3 without the extra condition `a₂ a₁ > a₀` (van den Driessche and Watmough (2002),
Theorem 2), item 4 beyond the local statement, items 5 and 6. -/
theorem_wanted r0_and_forward_bifurcation_of_staged_pneumonia_model (P : Params)
    (hP : P.Admissible) :
    (∀ y : ℝ → Fin 5 → ℝ, IsIntegralCurveOn y (fun _ => P.field) (Ici 0) → y 0 ∈ Feasible →
      (∀ t, 0 ≤ t → y t ∈ Feasible) ∧
      ∀ σ > 0, ∀ᶠ t in atTop, ∑ i, y t i ≤ P.Λ / P.μ + σ) ∧
    P.R0 = P.R₁ + P.R₂ ∧ P.field P.diseaseFree = 0 ∧
    (P.R0 < 1 → P.IsLocallyAsymptoticallyStable P.diseaseFree) ∧
    (1 < P.R0 →
      ∃ r > 0, ∀ s > 0, ∃ x₀ ∈ Feasible, dist x₀ P.diseaseFree < s ∧
        ∃ T : ℝ, 0 ≤ T ∧ ∃ y : ℝ → Fin 5 → ℝ, y 0 = x₀ ∧
          (∀ t ∈ Icc 0 T, HasDerivAt y (P.field (y t)) t) ∧
          (∀ t ∈ Icc 0 T, y t ∈ Feasible) ∧ r ≤ dist (y T) P.diseaseFree) ∧
    (P.R0 ≤ 1 → ∀ x, ¬ P.IsEndemicEquilibrium x) ∧
    (P.R0 = 1 →
      ∃ r > 0, ∀ b : ℝ, |b - P.β₂| < r → ({ P with β₂ := b } : Params).Admissible →
        1 < ({ P with β₂ := b } : Params).R0 →
          ∃ x, (({ P with β₂ := b } : Params).IsEndemicEquilibrium x ∧ (∀ i, 0 < x i) ∧
            ({ P with β₂ := b } : Params).IsLocallyAsymptoticallyStable x) ∧
            ∀ y, ({ P with β₂ := b } : Params).IsEndemicEquilibrium y → y = x) ∧
    (∀ q : ℝ, P.p ≤ q → q ≤ 1 → ({ P with p := q } : Params).R0 ≤ P.R0) ∧
    (0 < P.β₂ * P.u * P.δ → ∀ q : ℝ, P.p < q → q ≤ 1 →
      ({ P with p := q } : Params).R0 < P.R0)

end WantedExt.Biology.Epidemiology.StagedPneumoniaReproductionWanted
