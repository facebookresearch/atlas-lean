/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import MathlibExt.Analysis.ODE.LocalExponentialStability
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Reproduction ratio of a child–adult tuberculosis model with adult-only transmission

Fatmawati, Purwati, Riyudha and Tasman (2020) split a population into children and adults, each
with susceptible, latent, active and recovered tuberculosis classes. Children mature at rate `g`,
everyone dies naturally at rate `μ`, and only active adults transmit. This module states their
reproduction ratio (Eq. (4)), its threshold results for the disease-free equilibrium and the
endemic equilibrium, and the reproduction ratio (Eq. (3)) of their single-population model
(Eq. (1)).

## Main definitions

* `Params`, `Params.Valid`: the parameters of the model (Eq. (2)) and the page's assumptions.
* `Params.field`: the right-hand side of Eq. (2) on `ℝ⁸`.
* `Params.feasibleRegion`, `Params.dfe`: the region `Ω` and the disease-free equilibrium.
* `Params.newInfectionMatrix`, `Params.transferMatrix`, `Params.R0`: the next-generation
  matrices `F`, `V` and `R₀ = ρ(F V⁻¹)`.
* `Params.R0Formula`: the closed form of Eq. (4).
* `Params.quadA`, `Params.quadB`, `Params.quadC`: the coefficients of a quadratic which, for valid
  parameters with `R₀ > 1`, has a unique positive root giving the endemic level of active adults.
* `singleNewInfectionMatrix`, `singleTransferMatrix`: `F` and `V` of the single-population model.

## Main statement

* `reproductionRatio_threshold`: the formula for `R₀`, the threshold results and the
  single-population ratio `R₀ˢ`.

## References

* Fatmawati, U. D. Purwati, F. Riyudha and H. Tasman, *Optimal control of a discrete
  age-structured model for tuberculosis transmission*, Heliyon 6 (2020) e03030, Sections 2–3,
  Eqs. (1)–(4), https://doi.org/10.1016/j.heliyon.2019.e03030.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.ChildAdultTuberculosisWanted

open Filter Topology MathlibExt.Analysis.ODE

/-- **Parameters of the child–adult tuberculosis model**, with no sign assumptions: recruitment
`Λ` of children, maturation rate `g` of children into adults (the source's "child survival
rate"), natural death rate `μ`, and for children (`C`) and adults (`A`) the infection rates
`β_C, β_A`, progression rates `α_C, α_A` from latent to active, recovery rates `γ_C, γ_A`,
immunity loss rates `θ_C, θ_A` and tuberculosis death rates `d_C, d_A`. -/
structure Params where
  /-- Recruitment rate `Λ` into the child population. -/
  Λ : ℝ
  /-- Maturation rate `g` of children into adults. -/
  g : ℝ
  /-- Natural death rate `μ`, the same for children and adults. -/
  μ : ℝ
  /-- Infection rate `β_C` of children. -/
  βC : ℝ
  /-- Infection rate `β_A` of adults. -/
  βA : ℝ
  /-- Progression rate `α_C` of latent children to active tuberculosis. -/
  αC : ℝ
  /-- Progression rate `α_A` of latent adults to active tuberculosis. -/
  αA : ℝ
  /-- Recovery rate `γ_C` of active children. -/
  γC : ℝ
  /-- Recovery rate `γ_A` of active adults. -/
  γA : ℝ
  /-- Immunity loss rate `θ_C` of recovered children. -/
  θC : ℝ
  /-- Immunity loss rate `θ_A` of recovered adults. -/
  θA : ℝ
  /-- Tuberculosis death rate `d_C` of active children. -/
  dC : ℝ
  /-- Tuberculosis death rate `d_A` of active adults. -/
  dA : ℝ

namespace Params

/-- **Admissible parameters:** `Λ, μ > 0`, `β_C, β_A > 0`, and the other rates nonnegative. The
source assumes every parameter constant and nonnegative; positive `Λ` and `μ` make the
disease-free population `Λ / μ` positive and well defined. -/
structure Valid (p : Params) : Prop where
  Λ_pos : 0 < p.Λ
  μ_pos : 0 < p.μ
  βC_pos : 0 < p.βC
  βA_pos : 0 < p.βA
  g_nonneg : 0 ≤ p.g
  αC_nonneg : 0 ≤ p.αC
  αA_nonneg : 0 ≤ p.αA
  γC_nonneg : 0 ≤ p.γC
  γA_nonneg : 0 ≤ p.γA
  θC_nonneg : 0 ≤ p.θC
  θA_nonneg : 0 ≤ p.θA
  dC_nonneg : 0 ≤ p.dC
  dA_nonneg : 0 ≤ p.dA

/-- `η₁ = g + μ`, the non-infection exit rate of susceptible children. -/
def η₁ (p : Params) : ℝ := p.g + p.μ

/-- `η₂ = α_C + μ + g`, the exit rate of latent children. -/
def η₂ (p : Params) : ℝ := p.αC + p.μ + p.g

/-- `η₃ = α_A + μ`, the exit rate of latent adults. -/
def η₃ (p : Params) : ℝ := p.αA + p.μ

/-- `η₄ = γ_C + μ + g + d_C`, the exit rate of active children. -/
def η₄ (p : Params) : ℝ := p.γC + p.μ + p.g + p.dC

/-- `η₅ = γ_A + μ + d_A`, the exit rate of active adults. -/
def η₅ (p : Params) : ℝ := p.γA + p.μ + p.dA

/-- `η₆ = μ + g + θ_C`, the exit rate of recovered children. -/
def η₆ (p : Params) : ℝ := p.μ + p.g + p.θC

/-- `η₇ = μ + θ_A`, the exit rate of recovered adults. -/
def η₇ (p : Params) : ℝ := p.μ + p.θA

/-- **The child–adult tuberculosis model** (the source's Eq. (2)). For the state
`x = (S_C, S_A, E_C, E_A, I_C, I_A, R_C, R_A)` (`x 0 = S_C`, …, `x 7 = R_A`), the right-hand side
of

`S_C' = Λ + θ_C R_C - β_C S_C I_A - (μ + g) S_C`,
`S_A' = g S_C + θ_A R_A - β_A S_A I_A - μ S_A`,
`E_C' = β_C S_C I_A - (α_C + μ + g) E_C`,
`E_A' = β_A S_A I_A + g E_C - (α_A + μ) E_A`,
`I_C' = α_C E_C - (γ_C + μ + g + d_C) I_C`,
`I_A' = α_A E_A + g I_C - (γ_A + μ + d_A) I_A`,
`R_C' = γ_C I_C - (μ + g + θ_C) R_C`,
`R_A' = γ_A I_A + g R_C - (μ + θ_A) R_A`. -/
def field (p : Params) (x : Fin 8 → ℝ) : Fin 8 → ℝ :=
  ![p.Λ + p.θC * x 6 - p.βC * x 0 * x 5 - (p.μ + p.g) * x 0,
    p.g * x 0 + p.θA * x 7 - p.βA * x 1 * x 5 - p.μ * x 1,
    p.βC * x 0 * x 5 - (p.αC + p.μ + p.g) * x 2,
    p.βA * x 1 * x 5 + p.g * x 2 - (p.αA + p.μ) * x 3,
    p.αC * x 2 - (p.γC + p.μ + p.g + p.dC) * x 4,
    p.αA * x 3 + p.g * x 4 - (p.γA + p.μ + p.dA) * x 5,
    p.γC * x 4 - (p.μ + p.g + p.θC) * x 6,
    p.γA * x 5 + p.g * x 6 - (p.μ + p.θA) * x 7]

/-- The region `Ω` of biological interest: nonnegative states whose total population
`N = S_C + S_A + E_C + E_A + I_C + I_A + R_C + R_A` is at most `Λ / μ`. -/
def feasibleRegion (p : Params) : Set (Fin 8 → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ p.Λ / p.μ}

/-- The disease-free state `(Λ / (g + μ), g Λ / (μ (g + μ)), 0, 0, 0, 0, 0, 0)`, an equilibrium for
valid parameters (`Params.Valid`). -/
noncomputable def dfe (p : Params) : Fin 8 → ℝ :=
  ![p.Λ / (p.g + p.μ), p.g * p.Λ / (p.μ * (p.g + p.μ)), 0, 0, 0, 0, 0, 0]

/-- The new-infection matrix `F`: for valid parameters (`Params.Valid`), the Jacobian, at the
disease-free equilibrium, of the rates `(β_C S_C I_A, β_A S_A I_A, 0, 0)` at which new infections
enter the infected compartments `(E_C, E_A, I_C, I_A)`. Only `I_A` transmits, so the other columns
are zero; the `I_A` column is nonzero for valid parameters. -/
noncomputable def newInfectionMatrix (p : Params) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, p.βC * (p.Λ / (p.g + p.μ));
     0, 0, 0, p.βA * (p.g * p.Λ / (p.μ * (p.g + p.μ)));
     0, 0, 0, 0;
     0, 0, 0, 0]

/-- The transfer matrix `V`: the Jacobian of the other transfers
`(η₂ E_C, η₃ E_A - g E_C, η₄ I_C - α_C E_C, η₅ I_A - α_A E_A - g I_C)` of the infected
compartments `(E_C, E_A, I_C, I_A)`. -/
def transferMatrix (p : Params) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![p.η₂, 0, 0, 0;
     -p.g, p.η₃, 0, 0;
     -p.αC, 0, p.η₄, 0;
     0, -p.αA, -p.g, p.η₅]

/-- **The basic reproduction ratio** `R₀ = ρ(F V⁻¹)` of the model, the library's
`NextGenerationMatrix.R0` of `newInfectionMatrix` and `transferMatrix`. -/
noncomputable def R0 (p : Params) : ℝ :=
  MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0 p.newInfectionMatrix p.transferMatrix

/-- The closed form of the source's Eq. (4):
`g Λ [α_A β_A η₂ η₄ + β_C μ (α_A η₄ + α_C η₃)] / (μ η₁ η₂ η₃ η₄ η₅)`. -/
noncomputable def R0Formula (p : Params) : ℝ :=
  p.g * p.Λ * (p.αA * p.βA * p.η₂ * p.η₄ + p.βC * p.μ * (p.αA * p.η₄ + p.αC * p.η₃)) /
    (p.μ * p.η₁ * p.η₂ * p.η₃ * p.η₄ * p.η₅)

/-- The leading coefficient
`𝒜 = β_A β_C (η₃ η₅ η₇ - α_A γ_A θ_A) (η₂ η₄ η₆ - α_C γ_C θ_C)` of the endemic quadratic. -/
def quadA (p : Params) : ℝ :=
  p.βA * p.βC * (p.η₃ * p.η₅ * p.η₇ - p.αA * p.γA * p.θA) *
    (p.η₂ * p.η₄ * p.η₆ - p.αC * p.γC * p.θC)

/-- The linear coefficient `ℬ` of the endemic quadratic, the sum of
`η₁ η₂ η₄ η₆ β_A (η₃ η₅ η₇ - α_A γ_A θ_A)`,
`-g β_A β_C Λ (η₄ η₆ η₇ α_A + η₃ η₆ η₇ α_C + α_A α_C γ_C θ_A)` and
`η₃ η₅ η₇ β_C μ (η₂ η₄ η₆ - α_C γ_C θ_C)`. -/
def quadB (p : Params) : ℝ :=
  p.η₁ * p.η₂ * p.η₄ * p.η₆ * p.βA * (p.η₃ * p.η₅ * p.η₇ - p.αA * p.γA * p.θA) -
    p.g * p.βA * p.βC * p.Λ *
      (p.η₄ * p.η₆ * p.η₇ * p.αA + p.η₃ * p.η₆ * p.η₇ * p.αC + p.αA * p.αC * p.γC * p.θA) +
    p.η₃ * p.η₅ * p.η₇ * p.βC * p.μ * (p.η₂ * p.η₄ * p.η₆ - p.αC * p.γC * p.θC)

/-- The constant coefficient of the endemic quadratic,
`𝒞 = μ η₁ η₂ η₃ η₄ η₅ η₆ η₇ - g Λ η₆ η₇ [α_A β_A η₂ η₄ + β_C μ (α_A η₄ + α_C η₃)]`. -/
def quadC (p : Params) : ℝ :=
  p.μ * p.η₁ * p.η₂ * p.η₃ * p.η₄ * p.η₅ * p.η₆ * p.η₇ -
    p.g * p.Λ * p.η₆ * p.η₇ *
      (p.αA * p.βA * p.η₂ * p.η₄ + p.βC * p.μ * (p.αA * p.η₄ + p.αC * p.η₃))

end Params

/-- The new-infection matrix `F = (0, β Λ / μ; 0, 0)` of the single-population model (the source's
Eq. (1))

`S' = Λ + θ R - β S I - μ S`, `E' = β S I - (α + μ) E`, `I' = α E - (γ + μ + d) I`,
`R' = γ I - (μ + θ) R`,

in the infected compartments `(E, I)`: for `μ > 0`, the Jacobian of the new infections `(β S I, 0)`
at the disease-free equilibrium `S = Λ / μ`. -/
noncomputable def singleNewInfectionMatrix (Λ μ β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, β * (Λ / μ);
     0, 0]

/-- The transfer matrix `V = (α + μ, 0; -α, γ + μ + d)` of the single-population model (the
source's Eq. (1)): the Jacobian of the other transfers `((α + μ) E, (γ + μ + d) I - α E)` of the
infected compartments `(E, I)`. -/
def singleTransferMatrix (μ α γ d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![α + μ, 0;
     -α, γ + μ + d]

open Params

/-- **Reproduction ratio of the child–adult tuberculosis model with adult-only transmission.**
For admissible parameters (`Λ, μ, β_C, β_A > 0`, the other rates nonnegative) of the source's
Eq. (2):

* every initial state in the region `Ω = {x ≥ 0 : N ≤ Λ / μ}` has a solution defined for all
  `t ≥ 0`, and forward solutions starting in `Ω` stay in it for all `t ≥ 0`;
* `dfe = (Λ / (g + μ), g Λ / (μ (g + μ)), 0, …, 0)` is an equilibrium, and it is the only
  equilibrium whose infected compartments `E_C, E_A, I_C, I_A` vanish;
* the reproduction ratio `R₀ = ρ(F V⁻¹)` equals
  `g Λ [α_A β_A η₂ η₄ + β_C μ (α_A η₄ + α_C η₃)] / (μ η₁ η₂ η₃ η₄ η₅)` (Eq. (4));
* if `R₀ < 1`, the disease-free equilibrium is locally asymptotically stable: Lyapunov stable,
  and every forward solution starting close enough to it tends to it;
* if `R₀ > 1`, the disease-free equilibrium is not Lyapunov stable;
* the endemic quadratic `𝒜 x² + ℬ x + 𝒞` has `𝒜 > 0` and `𝒞 = -(R₀ - 1) μ η₁ ⋯ η₇`, and if
  `R₀ > 1`, then `𝒞 < 0` and there is an equilibrium in `Ω` whose `I_A` component is the unique
  positive root of the quadratic;
* for the single-population model (Eq. (1)) with `μ > 0` and the other parameters nonnegative,
  `R₀ˢ = ρ(F V⁻¹) = α β Λ / (μ (α + μ) (γ + μ + d))` (Eq. (3)).

Stability is relative to forward solutions, defined for all `t ≥ 0` (`IsForwardSolution`,
`IsLyapunovStable`). The source derives the invariance of `Ω` from the direction of the field on
its boundary and the stability of the disease-free equilibrium from Theorem 2 of van den
Driessche and Watmough (2002). The source does not state that the disease-free equilibrium is the
only equilibrium with no infected individuals. It also states that every component of the
endemic equilibrium is positive, which fails when some rates vanish (`R_C = R_A = 0` when
`γ_C = γ_A = 0`), so only the `I_A` component is asserted positive here.

Source: Fatmawati, U. D. Purwati, F. Riyudha and H. Tasman, "Optimal control of a discrete
age-structured model for tuberculosis transmission", Heliyon 6 (2020) e03030, Sections 2–3,
Eqs. (1)–(4), https://doi.org/10.1016/j.heliyon.2019.e03030. -/
theorem_wanted reproductionRatio_threshold (p : Params) (hp : p.Valid) :
    (∀ x₀ ∈ p.feasibleRegion, ∃ x : ℝ → Fin 8 → ℝ, IsForwardSolution p.field x ∧ x 0 = x₀) ∧
    (∀ x : ℝ → Fin 8 → ℝ, IsForwardSolution p.field x → x 0 ∈ p.feasibleRegion →
      ∀ t, 0 ≤ t → x t ∈ p.feasibleRegion) ∧
    p.field p.dfe = 0 ∧
    (∀ y : Fin 8 → ℝ, p.field y = 0 → y 2 = 0 → y 3 = 0 → y 4 = 0 → y 5 = 0 → y = p.dfe) ∧
    p.R0 = p.R0Formula ∧
    (p.R0 < 1 → IsLyapunovStable p.field p.dfe ∧
      ∃ r > 0, ∀ x : ℝ → Fin 8 → ℝ, IsForwardSolution p.field x → ‖x 0 - p.dfe‖ < r →
        Tendsto x atTop (𝓝 p.dfe)) ∧
    (1 < p.R0 → ¬ IsLyapunovStable p.field p.dfe) ∧
    0 < p.quadA ∧
    p.quadC = -(p.R0 - 1) * (p.μ * p.η₁ * p.η₂ * p.η₃ * p.η₄ * p.η₅ * p.η₆ * p.η₇) ∧
    (1 < p.R0 → p.quadC < 0 ∧
      ∃ e ∈ p.feasibleRegion, p.field e = 0 ∧ 0 < e 5 ∧
        p.quadA * e 5 ^ 2 + p.quadB * e 5 + p.quadC = 0 ∧
        ∀ y : ℝ, 0 < y → p.quadA * y ^ 2 + p.quadB * y + p.quadC = 0 → y = e 5) ∧
    (∀ Λ μ β α γ d : ℝ, 0 ≤ Λ → 0 < μ → 0 ≤ β → 0 ≤ α → 0 ≤ γ → 0 ≤ d →
      MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0 (singleNewInfectionMatrix Λ μ β)
          (singleTransferMatrix μ α γ d) =
        α * β * Λ / (μ * (α + μ) * (γ + μ + d)))

end WantedExt.Biology.Epidemiology.ChildAdultTuberculosisWanted
